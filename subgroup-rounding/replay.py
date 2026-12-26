"""Replay the checked implication with Isabelle2025-2 and Python 3.10+.
Default: normal build with the theory audit, source digests, finite tests.
--strict: fresh HOME and Pure parent, rebuilding only the ZF ancestors, with
full proof terms and a second check of this project's proofs in Isabelle/Pure.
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
    theories={p.relative_to(HERE).as_posix() for p in (HERE/"isabelle").rglob("*") if p.is_file()}
    if not theories<=seen:
        raise SystemExit("Unlisted files under isabelle/")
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
        if p.stem=="Audit_Abelian":
            text=text.replace("@{theory ZF}","@{theory BareZF}")
            final='in\n  writeln ("Audit passed'
            assert text.count(final)==1
            text=text.replace(final,(HERE/"tests"/"recheck.ML").read_text()+"\n"+final)
        p.write_text(text)
    root=(target/"ROOT").read_text()
    assert "= ZF +" in root
    (target/"ROOT").write_text(root.replace("= ZF +","= Pure +").replace(
        "  theories\n",'  sessions FOL\n  directories "Basic"\n  theories\n'))

def audit_record(root,strict,theory="Audit_Abelian"):
    """Show the two ML messages on installations with zstd available.

    The ML checks run inside every successful build independently of this
    convenience extraction from the Isabelle2025-2 log database.
    """
    if not shutil.which("zstd"):
        print("The audit ran in Isabelle. Install zstd to display the stored report here.")
        return
    dbs=list(root.rglob("Rounding_Choice.db"))
    if len(dbs)!=1:
        print("Unable to locate a unique log database for this build.")
        return
    with sqlite3.connect(dbs[0]) as db:
        c,data=db.execute("""select compressed,body from isabelle_exports
           where theory_name=? and name='PIDE/messages'""", ("Rounding_Choice."+theory,)).fetchone()
    if c:
        data=subprocess.run(["zstd","-qd","-c"],input=data,capture_output=True,check=True).stdout
    messages=[x.decode("utf-8") for x in data.split(b"\x05")
              if x.startswith((b"Audit passed for",b"Reconstructed the proof terms"))]
    for m in messages:
        print(m,flush=True)
    if len(messages)!=(2 if strict else 1):
        raise RuntimeError("Unexpected Isabelle audit record")

def replay():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isabelle",default="isabelle")
    parser.add_argument("--strict",action="store_true")
    parser.add_argument("--controls",action="store_true")
    args=parser.parse_args()
    if not __debug__:
        parser.error("Run with Python assertions enabled")
    source_check()
    subprocess.run([sys.executable,str(HERE/"tests"/"finite_checks.py")],check=True)
    ib=shutil.which(args.isabelle)
    if not ib:
        raise SystemExit("Pass --isabelle /path/to/Isabelle2025-2/bin/isabelle")
    ib=str(Path(ib).absolute())
    with tempfile.TemporaryDirectory(prefix="subgroup-replay-") as tmp:
        job=Path(tmp)
        env=dict(os.environ)
        tree=job/"isabelle"
        opts=["-v","-j1","-o","threads=3","-o","parallel_proofs=1","-o","timeout=600"]
        if args.strict:
            (job/"home").mkdir()
            env["HOME"]=str(job/"home")
            env.pop("ISABELLE_HOME_USER",None)
            ibhome=subprocess.check_output([ib,"getenv","-b","ISABELLE_HOME"],env=env,text=True).strip()
            bare(HERE/"isabelle",tree,Path(ibhome))
            opts.extend(["-o","record_proofs=2"])
        else:
            shutil.copytree(HERE/"isabelle",tree)
        version=subprocess.check_output([ib,"version"],env=env,text=True).strip()
        print(version, "strict" if args.strict else "standard",flush=True)
        subprocess.run([ib,"build",*opts,"-D",str(tree)],env=env,check=True)
        if args.strict:
            audit_record(job/"home",True)
    if args.controls:
        subprocess.run([sys.executable,str(HERE/"controls.py"),"--isabelle",ib],check=True)
    print("Replay passed.",flush=True)

if __name__=="__main__":
    replay()