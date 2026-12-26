"""Replay the checked equivalence with Isabelle2025-2 and Python 3.10+.
Default: normal build with the theory audit, source digests, finite tests.
--strict: fresh HOME and Pure parent, rebuilding only the ZF ancestors, with
full proof terms and a second check of this project's proofs in Isabelle/Pure.
--model PATH: with --strict also check the constructed reals using a local
checkout of IsarMathLib v1.35.0 (see verification.md).
--controls: build altered copies after the positive replay, see controls.py.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent

def source_check():
    manifest=HERE/"MANIFEST.sha256"
    if not manifest.is_file():
        raise SystemExit("MANIFEST.sha256 not found.")
    seen=set()
    for line in manifest.read_text().splitlines():
        digest,name=line.split("  ",1)
        p=(HERE/name).resolve()
        if HERE not in p.parents or not p.is_file() or digest!=hashlib.sha256(p.read_bytes()).hexdigest():
            raise SystemExit("Digest check failed for "+name)
        seen.add(name)
    for sub in ("isabelle", "model", "tests"):
        inputs={p.relative_to(HERE).as_posix() for p in (HERE/sub).rglob("*")
                if p.is_file() and "__pycache__" not in p.parts}
        if not inputs<=seen:
            raise SystemExit("Unlisted files under "+sub+"/")
    required={"replay.py", "controls.py", "tests/recheck.ML", "tests/finite_checks.py",
              "model/Audit_Eudoxus.thy", "model/Eudoxus_Banach.thy", "model/sources.sha256"}
    if not required<=seen:
        raise SystemExit("Missing script or model manifest entry")
    print(f"Matched {len(seen)} files to MANIFEST.sha256",flush=True)

def bare(source, target, home):
    """Prepare standard ZF without any AC/ZFC sibling in this build.

    Rename the umbrella ZF theory locally since 'ZF' is globally registered.
    The formal statements and proof scripts are unaltered. Attach extra ML
    to the audit to check individual reconstructed proof terms.
    """
    base=home/"src"/"ZF"
    shutil.copytree(source,target)
    basic=target/"Basic"
    basic.mkdir()
    for p in base.glob("*.thy"):
        if p.stem not in {"AC","Zorn","Cardinal_AC","InfDatatype","ZF","ZFC"}:
            shutil.copy2(p,basic/p.name)
    for p in base.glob("*.ML"):
        shutil.copy2(p,basic/p.name)
    shutil.copytree(base/"Tools",basic/"Tools")
    top=(base/"ZF.thy").read_text()
    assert "theory ZF imports" in top
    (basic/"BareZF.thy").write_text(top.replace("theory ZF imports","theory BareZF imports",1))
    for p in target.glob("*.thy"):
        text=re.sub(r'(?m)^(\s*imports\s+)ZF$',r'\1BareZF',p.read_text())
        if p.stem=="Audit_Banach":
            text=text.replace("@{theory ZF}","@{theory BareZF}")
            final='in\n  writeln ("Audit passed'
            assert text.count(final)==1
            text=text.replace(final,(HERE/"tests"/"recheck.ML").read_text()+"\n"+final)
        p.write_text(text)
    root=(target/"ROOT").read_text()
    assert "= ZF +" in root
    (target/"ROOT").write_text(root.replace("= ZF +","= Pure +").replace(
        "  theories\n",'  sessions FOL\n  directories "Basic"\n  theories\n'))

def memory_limits(isabelle, env):
    """Set tested heap limits in the fresh build home for the real model."""
    home=Path(env["HOME"]).resolve()
    setting=Path(subprocess.check_output([isabelle,"getenv","-b","ISABELLE_HOME_USER"],
                         env=env,text=True).strip())/"etc"/"settings"
    if home not in setting.resolve().parents:
        raise RuntimeError("Isabelle ignored temporary HOME")
    setting.parent.mkdir(parents=True,exist_ok=True)
    with setting.open("x") as f:
        f.write('ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms256m -Xmx1600m -Xss16m"\n')
        f.write('ML_OPTIONS32="--minheap 500 --maxheap 8500"\n')
        f.write('ML_OPTIONS64="--minheap 1000 --maxheap 12000"\n')

def concrete(target, checkout):
    """Include just the pinned Eudoxus dependencies, with local ZF imports."""
    model=HERE/"model"
    lib=target/"Eudoxus"
    lib.mkdir()
    deps=(model/"sources.sha256").read_text().splitlines()
    if len(deps)!=44 or len({s.split("  ",1)[-1] for s in deps})!=44:
        raise SystemExit("Expected 44 distinct IsarMathLib dependencies")
    for line in deps:
        digest,name=line.split("  ",1)
        if not re.fullmatch(r'\w+\.thy',name):
            raise SystemExit("Unexpected library name")
        source=checkout/"IsarMathLib"/name
        if not source.is_file() or digest!=hashlib.sha256(source.read_bytes()).hexdigest():
            raise SystemExit("Check IsarMathLib v1.35.0 source "+str(source))
        # Qualified ZF.X becomes X, which is in Basic/ for the strict build.
        lines=source.read_text().splitlines(keepends=True)
        body="".join(re.sub(r'\bZF\.(?=\w)', '', s) if s.startswith("theory ") else s
                     for s in lines)
        (lib/name).write_text(body)
    shutil.copy2(model/"Eudoxus_Banach.thy",target)
    audit=(model/"Audit_Eudoxus.thy").read_text()
    final='in\n  writeln ("Concrete model passed'
    assert audit.count(final)==1
    (target/"Audit_Eudoxus.thy").write_text(
        audit.replace(final,(HERE/"tests"/"recheck.ML").read_text()+"\n"+final))
    root=target/"ROOT"
    root.write_text(root.read_text().replace('directories "Basic"', 'directories "Basic" "Eudoxus"')
                    .replace("    Audit_Banach\n","    Audit_Eudoxus\n"))
    print("Matched 44 IsarMathLib dependencies to model/sources.sha256",flush=True)

def audit_record(root,strict,theory="Audit_Banach"):
    """Show the two ML messages on installations with zstd available.

    The ML checks run inside every successful build independently of this
    convenience extraction from the Isabelle2025-2 log database.
    """
    if not shutil.which("zstd"):
        print("The audit ran in Isabelle. Install zstd to display the stored report here.")
        return
    dbs=list(root.rglob("Basis_Choice.db"))
    if len(dbs)!=1:
        print("Unable to locate a unique log database for this build.")
        return
    with sqlite3.connect(dbs[0]) as db:
        c,data=db.execute("""select compressed,body from isabelle_exports
           where theory_name=? and name='PIDE/messages'""", ("Basis_Choice."+theory,)).fetchone()
    if c:
        data=subprocess.run(["zstd","-qd","-c"],input=data,capture_output=True,check=True).stdout
    messages=[x.decode("utf-8") for x in data.split(b"\x05")
              if x.startswith((b"Audit passed for",b"Concrete model passed",b"Reconstructed the proof terms"))]
    for m in messages:
        print(m,flush=True)
    if len(messages)!=(2 if strict else 1):
        raise RuntimeError("Unexpected Isabelle audit record")

def replay():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isabelle",default="isabelle")
    parser.add_argument("--strict",action="store_true")
    parser.add_argument("--controls",action="store_true")
    parser.add_argument("--model",type=Path,metavar="PATH")
    args=parser.parse_args()
    if args.model and not args.strict:
        parser.error("--model requires --strict")
    if not __debug__:
        parser.error("Run with Python assertions enabled")
    source_check()
    subprocess.run([sys.executable,str(HERE/"tests"/"finite_checks.py")],check=True)
    ib=shutil.which(args.isabelle)
    if not ib:
        raise SystemExit("Pass --isabelle /path/to/Isabelle2025-2/bin/isabelle")
    ib=str(Path(ib).absolute())
    with tempfile.TemporaryDirectory(prefix="banach-replay-") as tmp:
        job=Path(tmp)
        env=dict(os.environ)
        tree=job/"isabelle"
        opts=["-v","-j1","-o","threads=2" if args.model else "threads=3","-o","parallel_proofs=1","-o","timeout=1800"]
        if args.strict:
            (job/"home").mkdir()
            env["HOME"]=str(job/"home")
            env.pop("ISABELLE_HOME_USER",None)
            ibhome=subprocess.check_output([ib,"getenv","-b","ISABELLE_HOME"],env=env,text=True).strip()
            bare(HERE/"isabelle",tree,Path(ibhome))
            if args.model:
                memory_limits(ib,env)
                concrete(tree,args.model)
            opts.extend(["-o","record_proofs=2"])
        else:
            shutil.copytree(HERE/"isabelle",tree)
        version=subprocess.check_output([ib,"version"],env=env,text=True).strip()
        print(version, "strict" if args.strict else "standard",flush=True)
        subprocess.run([ib,"build",*opts,"-D",str(tree)],env=env,check=True)
        if args.strict:
            audit_record(job/"home",True)
            if args.model:
                audit_record(job/"home",True,"Audit_Eudoxus")
    if args.controls:
        subprocess.run([sys.executable,str(HERE/"controls.py"),"--isabelle",ib],check=True)
    print("Replay passed.",flush=True)

if __name__=="__main__":
    replay()