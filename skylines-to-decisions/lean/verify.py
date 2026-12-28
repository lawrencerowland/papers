"""Build, audit the written declarations and check that changes break the proof.
Run from this directory with Python 3 and the pinned Lean toolchain.
"""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
src = root / "Landscape"
files = sorted(src.glob("*.lean"))
if [p.stem for p in files] != [
        "Bridge","Decisions","Diagonal","Finite","Gates","Main",
        "Openings","Reflection","Segments","Sharp","Valley"]:
    raise SystemExit("Review the module list")
if (root/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.24.0":
    raise SystemExit("Review the Lean version")
def run(code, negative=False):
    return subprocess.run(["lake","env","lean","-DwarningAsError=true",
        *(["-DmaxErrors=100"] if negative else []),"--stdin"],input=code,
        cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)

decls=[]
for file in [*files, root/"Landscape.lean", root/"Claim.lean"]:
    code=file.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|sorryAx|axiom|admit|unsafe|native_decide|run_tac|implemented_by|opaque|run_cmd|private|partial|extern|ofReduceBool|ofReduceNat|set_option)\b",code):
        raise SystemExit("Review the proof method in "+file.name)
    ns=[]
    for line in code.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        if line.startswith("end "):
            if ns.pop()!=line.split()[1]:
                raise SystemExit("Namespace mismatch")
        m=re.match(r"^(theorem|lemma|def|abbrev|structure|instance|inductive) ([\w'.]+)",line)
        if m:
            decls.append((m[1],".".join(ns+[m[2]])))
    if ns:
        raise SystemExit("Unclosed namespace")
names=[n for _,n in decls]
counts=len(names),sum(k in ("theorem","lemma") for k,_ in decls),sum(n.startswith("Paper.") for n in names)
if counts != (157,133,8) or len(set(names))!=len(names):
    raise SystemExit("Review the list of declarations "+str(counts))

mutations=[
    ("climb","climbsAtMost f T b","climbsAtMost f T (b+1)"),
    ("climb","d ≤ r*e","d < r*e"),
    ("minimum_shared","IsLeast","IsGreatest"),
    ("guarantee","∧ sInf","∨ sInf"),
    ("guarantee","≤ r *","< r *"),
    ("guarantee","sInf (Possible","sSup (Possible"),
    ("finite_selection","∀ G : TerrainSet","∃ G : TerrainSet"),
    ("finite_selection","G ⊆ F","G ⊂ F"),
    ("two_maps","f ≠ g","f = g"),
    ("two_maps","fitsR N g d b","fitsR N g d (b+1)"),
    ("two_maps","400 ≤ b","400 < b"),
    ("two_maps","412 ≤ b","412 < b"),
    ("two_maps","Defensible N {f,g} b r ↔ 412","Defensible N {f,g} b r ↔ 400"),
    ("any_size","F.ncard = n","F.ncard = n+1"),
    ("any_size","G ⊂ F","G ⊆ F"),
    ("any_size","d = 4","d = 5"),
    ("any_size","Shared N F b d → 412 ≤ b","Shared N F b d → 412 < b"),
    ("any_size","Defensible coordinate F b r ↔ 412","Defensible coordinate F b r ↔ 400"),
    ("any_size","2 ≤ r*N.diag","1 ≤ r*N.diag"),
    ("valley","|a| ≤ 1.6","|a| ≤ 2"),
    ("valley","= (a,0)","= (-a,0)"),
    ("valley","800 - V.height a ≤ b","800 - V.height a < b"),
    ("no_bound","¬ Defensible coordinate F","Defensible coordinate F"),
    ("no_bound","G.ncard ≤ k","G.ncard ≤ k+1")
]
def controls():
    original=(root/"Claim.lean").read_text(encoding="utf-8")
    tests=original.split("theorem ",1)[0].replace("namespace Paper","namespace Controls").replace("open Landscape\n","open Landscape Landscape.Many\n")
    blocks=[]
    for i,(name,old,new) in enumerate(mutations):
        chunk=original.split("theorem "+name+" ",1)[1].split("\n\n",1)[0]
        statement,proof=chunk.split(" :=\n  ",1)
        if old not in statement:
            raise SystemExit("Review control "+name+" "+old)
        line=tests.count("\n")+1
        tests+="theorem test"+str(i)+" "+statement.replace(old,new,1)+" :=\n  "+proof+"\n\n"
        blocks.append((line,tests.count("\n"),name,old,new))
    report=run(tests+"end Controls\n",True)
    errors=[(int(n),msg.lower()) for n,msg in re.findall(r"(?m)^<stdin>:(\d+):\d+: error[^:]*: (.*)$",report.stdout)]
    if report.returncode!=1 or any("mismatch" not in msg for n,msg in errors):
        raise SystemExit("Unexpected control output "+str(errors)+"\n"+report.stdout[:1200])
    for a,b,name,old,new in blocks:
        if not any(a<=n<=b for n,_ in errors):
            raise SystemExit("Missing rejection "+name+" "+old+" -> "+new)
    print("Rejected all", len(blocks), "modified statements for type mismatches.",flush=True)
def audit():
    report=run((root/"Claim.lean").read_text(encoding="utf-8")+"\n"+"".join("#print axioms "+n+"\n" for n in names))
    if report.returncode:
        raise SystemExit(report.stdout[-1400:])
    allowed={"propext","Classical.choice","Quot.sound"}
    for n in names:
        p=re.search(r"'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]+)\]",report.stdout)
        if "'"+n+"' does not depend on any axioms" not in report.stdout:
            if not p or not {x.strip() for x in p[1].split(",")} <= allowed:
                raise SystemExit("Review axiom report for "+n)
    print("Axiom audit passed",counts,"(written declarations, theorems, paper statements).",flush=True)
if __name__=="__main__":
    subprocess.run(["lake","build"],check=True,cwd=root)
    subprocess.run(["lake","env","lean","-DwarningAsError=true","Claim.lean"],check=True,cwd=root)
    audit()
    controls()
    subprocess.run([sys.executable,"-B","cases.py"],check=True,cwd=root)
