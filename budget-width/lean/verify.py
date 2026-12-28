"""Build, audit the written declarations and check that changes break the proof.
Run from this directory with Python 3 and the pinned Lean toolchain.
"""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
src = root / "BudgetWidth"
files = sorted(src.glob("*.lean"))
if [p.stem for p in files] != ["Bound", "Claims", "Copies", "Linear", "Sharp", "Sweep"]:
    raise SystemExit("Review the module list")
if (root/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.24.0":
    raise SystemExit("Review the Lean version")
def run(code, negative=False):
    return subprocess.run(["lake","env","lean","-DwarningAsError=true",
        *(["-DmaxErrors=100"] if negative else []),"--stdin"],input=code,
        cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)

decls=[]
for file in [*files, root/"BudgetWidth.lean"]:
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
if counts != (84,50,10) or len(set(names))!=len(names):
    raise SystemExit("Review the list of declarations "+str(counts))

mutations=[
    ("repeated","(P r).card ≤ p","(P r).card ≤ p+1"),
    ("repeated","IsGreatest","IsLeast"),
    ("repeated","(fixed d h e M R)","(fixed d h (double e) M R)"),
    ("universal","c s x ≤ b","c s x < b"),
    ("universal","d x ≤ R*d y","d x < R*d y"),
    ("universal","∃ x, ∀ s","∀ s, ∃ x"),
    ("universal","Function.leftLim w (M/R^(j+1))","w (M/R^(j+1))"),
    ("universal","v + ∑","0 + ∑"),
    ("universal","m*R^k < M","m*R^k ≤ M"),
    ("two_states","IsLUB","IsGreatest"),
    ("two_states","j+1","j+2"),
    ("survey","2 * e x","e x"),
    ("survey","∃ h, Within f e h ∧","∀ h, Within f e h →"),
    ("fixed_upper","twice η","η"),
    ("varying_upper","twice η M","0"),
    ("fixed_optimal","(k:=k)","(k:=k+1)"),
    ("varying_optimal","varying η","fixed η"),
    ("fixed_linear","2*α*","α*"),
    ("varying_linear","4*α*","2*α*"),
    ("varying_linear","2*α*M","2*α*m")
]
def controls():
    original=(src/"Claims.lean").read_text(encoding="utf-8")
    tests=original.split("theorem ",1)[0].replace("namespace Paper","namespace Controls")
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
    report=run("import BudgetWidth\n"+"".join("#print axioms "+n+"\n" for n in names))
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
    audit()
    controls()
    subprocess.run([sys.executable,"-B","examples.py"],check=True,cwd=root)
