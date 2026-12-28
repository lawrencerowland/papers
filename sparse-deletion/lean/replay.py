"""Build and statement-check routines used by verify_all.py.
Requires Python >=3.10 and Mathlib v4.8.0 in Lean's search path. No downloads.
"""
from __future__ import annotations
import os
from pathlib import Path
import re
import shutil
import subprocess


ROOT = Path(__file__).resolve().parent
EARLIER = ["FamiliesOfSets","Interior","FamilyConclusion","NaturalTime","Blocks","Greedy","Growth","History","LimitsOfBlocks","Dynamics","InBothDirections","Idempotence","LongIntervals"]
ORDER = ["Means","Coordinates","BoxDensities","Projection","Avoiding","Observables","Cauchy","Corners","Windows","Sliding","BoxStep","Seminorm","Control","Telescope","CommonDay","Level","Gate","FiniteFactor","Grow","Seed","AllOrders","Smallest","Fibre","Continue","Together","Applications","Differences","HalfTurn","Robust"]
CHANGES = {
  "rank": [
    "systems A (r+1)",
    "systems A (r+2)"
  ],
  "containment": [
    "D \\ C",
    "C \\ D"
  ],
  "injective": [
    "fs A y",
    "fs Aᶜ y"
  ],
  "orders": [
    "everywhere G A",
    "everywhere G Aᶜ"
  ],
  "deletion": [
    "survives A",
    "survives Aᶜ"
  ],
  "dual": [
    "moduloZero (allTests G)",
    "allTests G"
  ],
  "q75": [
    "IPzero Z",
    "IPzero Zᶜ"
  ],
  "q67": [
    "Feedback.dcS",
    "Feedback.dcT"
  ],
  "almost": [
    "posPart C",
    "posPart Cᶜ"
  ],
  "deletion2": [
    "natural Z \\ B",
    "natural Z ∩ B"
  ],
  "dense": [
    "A ∩ C",
    "A ∩ Cᶜ"
  ],
  "discard": [
    "A \\ B",
    "B \\ A"
  ],
  "induction": [
    "r+1",
    "r+2"
  ],
  "origin": [
    "a.u r",
    "a.u (r+1)"
  ],
  "characteristic": [
    "v L ≤ ε",
    "v L ≥ ε"
  ],
  "factor": [
    "b ≤ corr",
    "b ≥ corr"
  ],
  "single": [
    "ε ≤ mean",
    "ε ≥ mean"
  ],
  "pieces": [
    "plentiful (natural Z)",
    "plentiful (natural Zᶜ)"
  ],
  "compact": [
    "posPart D",
    "posPart Dᶜ"
  ],
  "lower": [
    "(1/2)",
    "(1/3)"
  ],
  "depth": [
    "-1)*ε",
    "-2)*ε"
  ]
}


def need(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def run(d, *args, fail=False):
    env = os.environ.copy()
    extra = os.pathsep.join(str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p)
    env['LEAN_PATH'] = str(d) + os.pathsep + extra
    p = subprocess.run(args, cwd=d, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    need((p.returncode == 1 if fail else p.returncode == 0), (args,p.returncode,p.stdout))
    return p.stdout


def build(d, source, own):
    text = source.read_text(encoding='utf-8')
    wanted = re.findall(r'^#print axioms\s+(\S+)',text,re.M)
    if own:
        declared = re.findall(r'^theorem\s+(\S+)',text,re.M)
        need(len(wanted)==len(set(wanted))==len(declared)>0 and
             all(a==b or a.endswith('.'+b) for a,b in zip(wanted,declared)),source)
        need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b',re.sub(r'/-.*?-/','',text,flags=re.S)),source)
    shutil.copyfile(source,d/source.name)
    out = run(d,'lean','-o',source.stem+'.olean',source.name)
    need('warning:' not in out and 'error:' not in out, out)
    found = []
    for line in out.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
        need(m is not None, (source,line))
        deps = set(m.group(2).split(', ')) if m.group(2) else set()
        need(deps <= {'propext','Classical.choice','Quot.sound'},line)
        found.append(m.group(1))
    need(wanted==found,(source,wanted,found))
    print(f"  {source.stem:<19} {len(found):3} declarations audited",flush=True)
    return len(found)


def control(d, name):
    lines = (ROOT/name).read_text(encoding='utf-8').splitlines()
    (d/name).write_text('\n'.join(lines)+'\n',encoding='utf-8')
    need(not run(d,'lean',name).strip(), name)
    regions = []
    for idx,line in enumerate(lines):
        if '-- TEST ' not in line:
            continue
        label = line.split('-- TEST ')[1]
        old,new = CHANGES[label]
        need(line.count(old)==1,line)
        lines[idx]=line.replace(old,new)
        nextblank=lines.index('',idx+1)
        regions.append((idx+1,nextblank,label))
    wrong='Altered'+name
    (d/wrong).write_text('\n'.join(lines)+'\n',encoding='utf-8')
    out=run(d,'lean',wrong,fail=True)
    errors = [int(n) for n in re.findall(r'^'+re.escape(wrong)+
                    r':(\d+):\d+: error: (?:application )?type mismatch', out,re.M)]
    need(len(errors)==len(regions)==out.count('error:') and
         all(lo <= n <= hi for (lo,hi,_),n in zip(regions,errors)),out)
    print(f"{name}: {len(errors)} correct statements accepted, {len(errors)} altered versions rejected",
          flush=True)
    return {label for _,_,label in regions}
