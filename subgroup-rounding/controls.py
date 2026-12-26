"""Reject deliberate changes to the forward proof, one fresh copy at a time."""
from pathlib import Path
import argparse
import subprocess
import tempfile
import shutil
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE / "isabelle"
SESSION = "Rounding_Choice"
EXPLICIT = "theorem subgroup_choice_explicit:"
CASES = [
    # These first four must be caught by the separate audit or Isabelle's
    # refusal to admit an unproved statement. Each is a change to a copy.
    ("ImportChoice", "Audit_Abelian", "imports Abelian_Choice",
     'imports Abelian_Choice "ZF.AC"', "Unexpected import"),
    ("ExtraAxiom", "Abelian_Choice", EXPLICIT,
     'axiomatization where added: "0=0"\n\n'+EXPLICIT, "Definition check"),
    ("ExtraPremise", "Abelian_Choice", EXPLICIT+'\n  "',
     EXPLICIT+'\n  "0=0 \\<Longrightarrow> ', "The explicit theorem changed"),
    ("Admission", "Abelian_Choice", EXPLICIT,
     'lemma unproved: "False" sorry\n\n'+EXPLICIT, "Oracle dependency|[Ss]orry|[Cc]heat|[Pp]roof may be skipped"),
    # Here the ordinary proof methods themselves must fail.
    ("WrongDivisor", "Rounding", '(x $+ #2 $* y) zdiv #2', '(x $+ #2 $* y) zdiv #3',
     "proof method|Failed to finish|OF: no unifiers"),
    ("WrongTranslate", "Rounding", 'round_in(B,f,wp(A,h,wd(A,k)))=wp(A,round_in(B,f,h),k)',
     'round_in(B,f,wp(A,h,k))=wp(A,round_in(B,f,h),k)',
     "proof method|Failed to finish|OF: no unifiers|Failed to apply"),
    ("NoDouble", "Rounding", 'wm(A,x,round_in(B,f,wd(A,x)))"',
     'wm(A,x,round_in(B,f,x))"', "proof method|Failed to finish|OF: no unifiers|Failed to apply"),
    ("IgnoreBlock", "Even_Blocks", r'assumes a: "oddz(block_total(points(L),w,{C}\<times>C))"',
     r'assumes a: "oddz(block_total(points(L),w,points(L)))"', "proof method|Failed to finish|OF: no unifiers|Failed to apply"),
    ("ChangeCoset", "Rounding", r'and h: "wm(A,x,y)\<in>H"',
     r'and h: "wm(A,x,x)\<in>H"', "proof method|Failed to finish|OF: no unifiers|Failed to apply"),
    ("TrivialTarget", "Abelian_Choice", "END", "END", "The explicit theorem changed"),
]

def change(case, root):
    label, theory, old, new, _ = case
    target = root / label
    shutil.copytree(SRC, target)
    for name in ("ROOT", "Audit_Abelian.thy"):
        p = target / name
        p.write_text(p.read_text().replace(SESSION, "Check_"+label))
    p = target / (theory+".thy")
    text = p.read_text()
    if label == "TrivialTarget":
        text, tail = text.split(EXPLICIT)
        proof, sep, rest = tail.partition("\n\ntheorem doubles_choice_explicit:")
        if not sep or "NS_ab_implies_AC[unfolded" not in proof:
            raise ValueError("Explicit theorem not located")
        text += EXPLICIT + ' "0=0" by (rule refl)' + sep + rest
    else:
        old, new = (x.replace("@",chr(96)) for x in (old, new))
        if text.count(old) != 1:
            raise ValueError(f"{label} matches {text.count(old)} times")
        text = text.replace(old,new)
    p.write_text(text)
    return target

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isabelle", default="isabelle")
    parser.add_argument("--logs", type=Path)
    parser.add_argument("cases",nargs="*")
    args = parser.parse_args()
    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
    tests = [c for c in CASES if not args.cases or c[0] in args.cases]
    if set(args.cases)-{c[0] for c in tests}:
        parser.error("unknown test name")
    with tempfile.TemporaryDirectory(prefix="subgroup-rejection-") as tmp:
        dirs = [change(case, Path(tmp)) for case in tests]
        good = 0
        for case, p in zip(tests,dirs):
            label, thy, _, _, expected = case
            cmd = [args.isabelle,"build","-v","-j1","-o","threads=3","-o","timeout=100",
                   "-o","parallel_proofs=1","-D",str(p)]
            r = subprocess.run(cmd, stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if args.logs:
                (args.logs/(label+".log")).write_text(r.stdout)
            msg = "\n".join(x for x in r.stdout.splitlines() if x.startswith("***"))
            loc = "Audit_Abelian" if label in ("ImportChoice","ExtraAxiom","TrivialTarget","ExtraPremise") else thy
            if label=="Admission" and "Oracle dependency" in msg:
                loc = "Audit_Abelian"
            passed = (r.returncode != 0 and re.search(expected,msg) and
                      (loc+".thy") in msg and not re.search(r"Timeout|timed out|[Oo]ut of memory|[Kk]illed",msg))
            if passed:
                good += 1
                print("REJECTED", label, "at",loc, "—", re.sub(r'/[^"]+/([^"/]+[.]thy)',r'\1',msg.splitlines()[0])[:110],flush=True)
            else:
                print("REVIEW", label, f"(exit {r.returncode})",msg[:650] or r.stdout[-300:],flush=True)
        print(f"{good}/{len(tests)} rejected at the intended checks.",flush=True)
        return int(good!=len(tests))

if __name__ == "__main__":
    sys.exit(main())
