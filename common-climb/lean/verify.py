"""Build, audit the written declarations and check that changes break the proof.
Run from this directory with Python 3 and the pinned Lean toolchain.
"""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
src = root / "Grooves"
files = sorted(src.glob("*.lean"))
if [p.stem for p in files] != [
        "Answers","Array","AxisMax","Band","BaseBand","Belt","BeltShape",
        "BeltSlope","Bump","Ceiling","Clearance","Collar","Complete","Controlled",
        "Core","Crossing","Cycles","Depth","Dichotomy","Dip","Direction",
        "Divide","Dome","Downhill","Evidence","Exits","Exposure","Fan",
        "FanBound","FixedRecord","Flanks","Flat","Frequency","Gate","Gauge",
        "Grid","Growth","Heights","Improve","Join","Known","Landscape",
        "Latitude","Layer","Main","Mask","OneSwitch","Peaks","Phase",
        "PhaseBound","Place","PlainRecord","Polar","Price","Primitive","Profile",
        "Radial","Reading","Realise","Records","Rigidity","Rim","Rings",
        "Rise","Saving","Scale","Seam","Shape","Sharp","Shrinking",
        "SideMax","Slices","Spine","SplitRadius","Spur","SpurShape","Strict",
        "Summit","SummitPeak","Summits","Survey","Switch","Tents","Tilt",
        "TiltAxis","TiltForced","TiltLocal","TiltMatch","TiltPeaks","TiltRate","TiltSurface",
        "TiltSurvey","Toll","Track","TrackClock","TrackCost","TrackSpeed","ValueRecords",
        "Variation","Walk","Weight","Windows","Witness"]:
    raise SystemExit("Review the module list")
if (root/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.24.0":
    raise SystemExit("Review the Lean version")
def run(code, negative=False):
    return subprocess.run(["lake","env","lean","-DwarningAsError=true",
        *(["-DmaxErrors=100"] if negative else []),"--stdin"],input=code,
        cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)

decls=[]
for file in [*files, root/"Grooves.lean", root/"Claim.lean"]:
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
        line=re.sub(r"^@\[[^\]]+\]\s+","",line)
        m=re.match(r"^(theorem|lemma|def|abbrev|structure|instance|inductive) ([\w'.]+)",line)
        if m:
            decls.append((m[1],".".join(ns+[m[2]])))
    if ns:
        raise SystemExit("Unclosed namespace")
names=[n for _,n in decls]
counts=len(names),sum(k in ("theorem","lemma") for k,_ in decls),sum(n.startswith("Paper.") for n in names)
if counts != (1129,937,30) or len(set(names))!=len(names):
    raise SystemExit("Review the list of declarations "+str(counts))

mutations=[
    ("common_price", "bestPass g = 400", "bestPass g = 412"),
    ("common_price", "∀ p, |f p - g p| ≤ δ", "∀ p, |f p - g p| = 0"),
    ("common_price", "∀ u ∈", "∃ u ∈"),
    ("common_price", "sInf", "sSup"),
    ("feasible", "Journey N P Q 8", "Journey N P Q 4"),
    ("many_small_dips", "1599.99", "1600"),
    ("definite_route", "climbsAtMost f T L", "climbsAtMost f T (L/2)"),
    ("under_cap", "∃ b < L", "∃ b ≤ L"),
    ("not_attained", "price N f g < L", "price N f g = L"),
    ("linear_growth", "100*π", "10*π"),
    ("feasible_cap", "800 < L", "900 < L"),
    ("clearance", "0.8*L", "0.7*L"),
    ("geometry_to_price", "L-11*η", "L-10*η"),
    ("one_centimetre", "1400.01", "1400.02"),
    ("exact_supremum", "IsLUB", "IsGLB"),
    ("exact_supremum", "hδ : 0 < δ", "hδ : 0 ≤ δ"),
    ("exact_supremum", "800 < L", "800 ≤ L"),
    ("exact_supremum", "c} L", "c} (L-1)"),
    ("all_rulers", "∀ N", "∃ N"),
    ("all_rulers", "L-ε < price", "L < price"),
    ("grid_and_slack", "4 ≤ d", "4 < d"),
    ("grid_and_slack", "R.step P Q+ε", "R.step P Q"),
    ("straight_price", "euclidean.step P Q", "euclidean.step P Q + 1"),
    ("exact_and_cheap", "¬ ∃ e", "∃ e"),
    ("fixed_euclidean", "fitsR euclidean f₀", "fitsR coordinate f₀"),
    ("flat_records", "0 < ε", "0 ≤ ε"),
    ("record_test", "1-e", "1+e"),
    ("record_test", "M < price", "M = price"),
    ("vanishing_cuts", "h p-f n p", "f n p-h p"),
    ("vanishing_cuts", "q.1.step P Q < q.2.1", "q.1.step P Q ≤ q.2.1"),
    ("vanishing_cuts", "400+(n:ℝ)", "800+(n:ℝ)"),
    ("missing_record", "¬ ∃ e", "∃ e"),
    ("whole_record", "fitsR N f (d+r) b", "fitsR N f d b"),
    ("whole_record", "400 ≤ b → sInf", "399 ≤ b → sInf"),
    ("whole_record", "sInf (F '' budgetRegion N h) + r", "sInf (F '' budgetRegion N h)"),
    ("instability", "≤ ENNReal.ofReal (1/((n:ℝ)+1))", "≤ 0"),
    ("instability", "budgetRegion N (f n) ⊆ budgetRegion N h", "budgetRegion N (f n) = budgetRegion N h"),
    ("instability", "value (budgetRegion N h) F + 1/((n:ℝ)+1)", "value (budgetRegion N h) F"),
    ("slope_budget", "s*d/2", "s*d/4"),
    ("slope_budget", "s * N.step x y", "s"),
    ("controlled", "C + 100*π*M n", "C"),
    ("controlled", "1/((n:ℝ)+1)/2 ≤ e", "0 < e"),
    ("controlled", "400 + M n < price", "400 + 2*M n < price"),
    ("single_switch", "d+√(d^2-8)", "d"),
    ("single_switch", "b/2+L*d/4", "b/2+L*d/8"),
    ("single_switch", "L*√(d^2-8)/2", "0"),
    ("switch_limit", "200+L*√2/2 < y", "200+L/2 < y"),
    ("one_metre", "price N f g < 945", "price N f g < 944"),
    ("switch_paths", " ∨", " ∧"),
    ("switch_paths", "Splice.via U T ht", "Splice.via T U ht")
]
def controls():
    original=(root/"Claim.lean").read_text(encoding="utf-8")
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
    # #print axioms checks each reader-facing statement separately. For the
    # whole project, share the visited set of Lean's own axiom collector.
    selected=[n for n in names if n.startswith('Paper.') or '--individual' in sys.argv]
    sweep="""open Lean
#eval show Lean.CoreM Unit from do
  let ds : Array Lean.Name := #[""" + ",\n    ".join("``"+n for n in names) + """]
  let env ← Lean.getEnv
  for d in ds do
    unless (env.checked.get.find? d).isSome do throwError "missing declaration"
  let (_, st) := ((ds.forM Lean.CollectAxioms.collect).run env).run {}
  Lean.logInfo m!"Audited {ds.size}, axioms {st.axioms}"
"""
    report=run((root/"Claim.lean").read_text(encoding="utf-8")+"\n"+
        "".join("#print axioms "+n+"\n" for n in selected)+sweep)
    if report.returncode:
        raise SystemExit(report.stdout[-1400:])
    allowed={"propext","Classical.choice","Quot.sound"}
    all_report=re.search(r"Audited (\d+), axioms \[([^\]]+)\]",report.stdout)
    if (not all_report or int(all_report[1])!=len(names) or
        not {x.strip() for x in all_report[2].split(",")} <= allowed):
        raise SystemExit("Review the joint axiom report")
    for n in selected:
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
