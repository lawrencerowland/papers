"""Reject deliberate changes to the proof and frozen claims, one fresh copy at a time."""
from pathlib import Path
import argparse
import subprocess
import tempfile
import shutil
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE / "isabelle"
SESSION = "Basis_Choice"
EXPLICIT = "lemmas explicit_Banach_choice=real_field.choice_without_abbreviations[OF ordered_coefficients.complete_ordered,\n    unfolded ordered_coefficients_def word_field_def ordered_coefficients_axioms_def]"
FAIL = "Failed to apply (initial )?proof method|Failed to finish proof|OF: no unifiers|Failed to refine"
CASES = [
    ("ImportChoice", "Audit_Banach", "imports Explicit_Choice",
     'imports Explicit_Choice "ZF.AC"', "Unexpected import"),
    ("ExtraAxiom", "Explicit_Choice", EXPLICIT,
     'axiomatization where added: "0=0"\n\n'+EXPLICIT, "Definition check"),
    ("ExtraPremise", "Explicit_Choice", EXPLICIT,
     "lemmas original_target=real_field.choice_without_abbreviations[OF ordered_coefficients.complete_ordered,\n    unfolded ordered_coefficients_def word_field_def ordered_coefficients_axioms_def]\n\nlemma prepend: \"\\<lbrakk>A; B\\<rbrakk> \\<Longrightarrow> B\" by assumption\nlemmas explicit_Banach_choice=prepend[where A=\"0=0\", OF _ original_target]", "The explicit theorem changed"),
    ("Admission", "Explicit_Choice", EXPLICIT,
     'lemma unproved: "False" sorry\n\n'+EXPLICIT, "Oracle dependency|[Ss]orry|[Cc]heat|[Pp]roof may be skipped"),
    ("TrivialTarget", "Explicit_Choice", EXPLICIT, 'theorem explicit_Banach_choice: "0=0" by (rule refl)',
     "The explicit theorem changed"),
    # The following changes should break the mathematical proofs.
    ("LostView", "Equal_Slots", r"view_index(J,\<lambda>t. \<lambda>b\<in>U. F(i,t,b),g)",
     r"view_index(J,\<lambda>t. \<lambda>b\<in>U. F(i,t,b),0)", FAIL),
    ("OneSlot", "Small_Views", r"fst(q)\<noteq>snd(q) \<and> F(fst(q))=F(snd(q))",
     r"F(fst(q))=F(snd(q))", FAIL),
    ("FirstColumn", "Row_Files", "t=earliest(r,locations(T,z,M`b))}", "t=earliest(r,T)}", FAIL),
    ("OldNamesOnly", "Row_Files", "cost_set(T,p,q) \\<equiv> (\\<Union>t\\<in>mismatch(T,p,q). domain(p`t)\\<union>domain(q`t))\"", "cost_set(T,p,q) \\<equiv> (\\<Union>t\\<in>mismatch(T,p,q). domain(p`t))\"", FAIL),
    ("AllowCollisions", "Mask_Words", "p\\<in>inj(X,Pow(I))", "p\\<in>X -> Pow(I)", FAIL),
    ("RepeatedBucket", "Stage_Buckets", "bucket(i) \\<equiv> uses_at(i)-(\\<Union>h\\<in>i. uses_at(h))", "bucket(i) \\<equiv> uses_at(i)", FAIL),
    ("SuppressAll", "Block_Readings", "active(C) \\<equiv> {b\\<in>B. \\<exists>i\\<in>C. vec(b)`i\\<noteq>z0}", "active(C) \\<equiv> 0", FAIL),
    ("NoCommonWord", "Block_Readings", "finite_tail(C,x) \\<equiv> vdiff(B,anchored(C,x),s`anchored(C,x))", "finite_tail(C,x) \\<equiv> anchored(C,x)", FAIL),
    ("ReverseSign", "Block_Readings", "witness(C,x) \\<equiv> vdiff(points,one_at(x),synthesis(C,x))", "witness(C,x) \\<equiv> vplus(points,one_at(x),synthesis(C,x))", FAIL),
    ("EmptyRow", "Tagged_Arrays", "tagged(domain(s),rows(domain(s),A,\\<lambda>i. s`i))", "tagged(0,rows(domain(s),A,\\<lambda>i. s`i))", FAIL),
    ("SomeSuperset", "Balanced_Kernel", "\\<exists>F\\<in>Fin(C). \\<forall>G\\<in>Fin(C). F\\<subseteq>G \\<longrightarrow> P(G)", "\\<exists>F\\<in>Fin(C). \\<exists>G\\<in>Fin(C). F\\<subseteq>G \\<and> P(G)", FAIL),
    ("OneVote", "Consensus", "unanimous(D,M,j) \\<equiv> {d\\<in>D. \\<forall>w\\<in>M. w`j=d}", "unanimous(D,M,j) \\<equiv> {d\\<in>D. \\<exists>w\\<in>M. w`j=d}", FAIL),
    ("DropSpanning", "Finite_Spanning", "(\\<forall>x\\<in>V. \\<exists>c\\<in>smallv(A). combine(V,o,P,R,c,vsupp(A,c))=x)", "(\\<exists>x\\<in>V. \\<exists>c\\<in>smallv(A). combine(V,o,P,R,c,vsupp(A,c))=x)", FAIL),
]

def change(case, root):
    label, theory, old, new, _ = case
    target = root / label
    shutil.copytree(SRC, target)
    for name in ("ROOT", "Audit_Banach.thy"):
        p = target / name
        p.write_text(p.read_text().replace(SESSION, "Check_"+label))
    p = target / (theory+".thy")
    text = p.read_text()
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
    with tempfile.TemporaryDirectory(prefix="basis-rejection-") as tmp:
        dirs = [change(case, Path(tmp)) for case in tests]
        good = 0
        for case, p in zip(tests,dirs):
            label, thy, _, _, expected = case
            cmd = [args.isabelle,"build","-v","-j1","-o","threads=3","-o","timeout=200",
                   "-o","parallel_proofs=1","-D",str(p)]
            r = subprocess.run(cmd, stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if args.logs:
                (args.logs/(label+".log")).write_text(r.stdout)
            msg = "\n".join(x for x in r.stdout.splitlines() if x.startswith("***"))
            loc = "Audit_Banach" if label in ("ImportChoice","ExtraAxiom","TrivialTarget","ExtraPremise") else thy
            if label=="Admission" and "Oracle dependency" in msg:
                loc = "Audit_Banach"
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
