"""Lean 4 replay using the pinned earlier Papers checkout. No public writes."""
import argparse
import os
import re
import subprocess as sp
from pathlib import Path
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("papers",type=Path,help="local checkout of lawrencerowland/papers")
args = parser.parse_args()
papers = args.papers.resolve()
earlier = papers / 'two-summits/lean'
expected = '6aeb2476869abf64424bec73fd1bc0f1e735bf15'
if (papers / '.git').exists():
    head = sp.check_output(['git','rev-parse','HEAD'],cwd=papers,text=True).strip()
    if head != expected:
        print('Different checkout. The reference run used', expected)
if (earlier/'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.24.0':
    raise SystemExit("Review the Lean version")
sp.run(['lake','build','Paired.Conventions','Paired.Climb','Mathlib.Analysis.Calculus.Deriv.Abs'],cwd=earlier,check=True)
def lake_env(name):
    return sp.check_output(['lake','env','printenv',name],cwd=earlier,text=True).strip()
lean = sp.check_output(['lake','env','which','lean'],cwd=earlier,text=True).strip()
le_path = os.pathsep.join(str((earlier / d).resolve()) for d in lake_env('LEAN_PATH').split(os.pathsep) if d)
MODULES = ["Control","Contact","Angle","Area","Test","Readings","Hollow","Limit","Source","Clocks","Read","Length","Blend","Negative","Profiles","Law","Station","Patch","Scale","Ridge","Coordinates","Terrain","Background","Critical","Pass","Exclude","PairArea","Survey","Main","Halving","Corner","Slope","Bend","Template","Peaks","Sections","Variation","One","Minimal","Knots","Quantiles","Finite","Combined"]
NAMES = 514
CONTROLS = [
  [
    "Claim",
    "s + C * ε ^ 2",
    "s + C * ε ^ 3",
    "substitute a cubic width"
  ],
  [
    "Claim",
    "Ico s (s+u)",
    "Ioo s (s+u)",
    "omit central mass"
  ],
  [
    "Area",
    "Real.log (R/a)) ≤",
    "2 * Real.log (R/a)) ≤",
    "double annulus coefficient"
  ],
  [
    "Claim",
    "\\ {m}))",
    "\\ ∅))",
    "allow an isolated height"
  ],
  [
    "Claim",
    "below W.D 0 W.d z",
    "below W.D 0 (1/2) z",
    "keep a full length for the hollow"
  ],
  [
    "Claim",
    "Measure.map V.T (volume.restrict (Icc (-1) 2))",
    "Measure.map V.T (volume.restrict (Icc (-1) 1))",
    "shorten just one hollow profile"
  ],
  [
    "Negative",
    "2*W.a z + W.b z = 2*P.A z + z",
    "2*W.a z + W.b z = P.A z + z",
    "lose the reflected negative branch"
  ],
  [
    "Claim",
    "s ∈ E ∧ s ≠ sInf E",
    "s ∈ E",
    "include the missing minimum"
  ],
  [
    "Claim",
    "s = 400 + 50 / 2^n",
    "s = 400 + 50 / 2^(n+1)",
    "start halving one step too late"
  ],
  [
    "Claim",
    "bestPass f = 400)",
    "bestPass f = 450)",
    "exclude the top permitted pass"
  ],
  [
    "Survey",
    "volume (P.portion W.T 2 J)",
    "volume (P.portion W.T 1 J)",
    "discard part of the second chart"
  ],
  [
    "Pass",
    "bestPass W.hill = P.metres W.z",
    "bestPass W.hill = P.m",
    "replace the realised height by the limit"
  ],
  [
    "Claim",
    "400 - c*|y|) atTop",
    "400 + c*|y|) atTop",
    "reverse the limiting corner"
  ],
  [
    "Claim",
    "-c^2 * 2^n / 200",
    "-c^2 * 2^n / 100",
    "double the asserted rate of change"
  ],
  [
    "Bend",
    "∃ z ∈ Ioo (x-2*d/c) x",
    "∃ z ∈ Ioo x (x+2*d/c)",
    "put the bend on the other side of the crossing"
  ],
  [
    "Claim",
    "|(Measure.map f ground).real (Ioi u) - μ.real (Ioi u)|",
    "|(Measure.map f ground).real (Ioi l) - μ.real (Ioi l)|",
    "repeat the lower reading in place of the upper"
  ],
  [
    "Claim",
    "|bestPass f-m| < δ",
    "|bestPass f-m| < 800",
    "remove the required proximity of the pass"
  ],
  [
    "Readings",
    "μ.real (Ioc l u) + 2*η",
    "μ.real (Ioc l u) + 3*η",
    "ask for an unproved band margin"
  ],
  [
    "Claim",
    "∀ᶠ n : ℕ in atTop,",
    "∀ n : ℕ,",
    "impose a late-sequence conclusion from the first term"
  ],
  [
    "Claim",
    "0 < h ∧ h < 800",
    "0 ≤ h ∧ h ≤ 800",
    "allow either endpoint as a pass"
  ],
  [
    "Claim",
    "∀ z ∈ S, (Measure.map f ground).real (Ioi z)",
    "∀ z ∈ S, (Measure.map f ground).real (Ioi (z+1))",
    "shift every requested height by a metre"
  ],
  [
    "Claim",
    "‖fderiv ℝ (fderiv ℝ f) p‖ ≤ H",
    "‖fderiv ℝ (fderiv ℝ f) p‖ ≤ 1",
    "fix the single-reading bound in advance"
  ],
  [
    "Combined",
    "|z-400| < ρ",
    "|z-400| < 800",
    "remove the restriction to one local reading"
  ],
  [
    "Combined",
    "bestPass g = 450",
    "bestPass g = 400",
    "force the reference pass to equal the forbidden height"
  ],
  [
    "Knots",
    "F u + G u - z",
    "F u + G u + z",
    "reverse the adjustment at a smooth join"
  ]
]
sources = {name: (root/'Missing'/f'{name}.lean').read_text() for name in MODULES}
sources['Claim'] = (root/'Claim.lean').read_text()
bad = r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|implemented_by|partial|opaque|extern)\b'
for name, src in sources.items():
    if re.search(bad,src):
        raise SystemExit("Unreviewed mechanism in " + name)

def run(arguments, data=None):
    result = sp.run([lean, '-DwarningAsError=true', *arguments], cwd=root, env=env,
                    input=data, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    return result

def require_ok(result):
    if result.returncode:
        print(result.stdout)
        result.check_returncode()

def declarations(source):
    names = []
    stack = []
    for line in source.splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif line.startswith('end '):
            if stack.pop() != line.split()[1]:
                raise SystemExit("Incorrect namespace")
        m = re.match(r"^(?:@\[.*?\] )?(?:theorem|lemma|def|structure|abbrev|inductive|instance) ([\w'.]+)",line)
        if m:
            names.append('.'.join([*stack, m[1]]))
    if stack:
        raise SystemExit('Unclosed namespace')
    return names

with TemporaryDirectory() as tmp:
    (Path(tmp)/'Missing').mkdir()
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + le_path)
    names = []
    for name, src in sources.items():
        if name != 'Claim':
            names.extend(declarations(src))
            require_ok(run(['-o',str(Path(tmp)/'Missing'/f'{name}.olean'),f'Missing/{name}.lean']))
        else:
            require_ok(run(['Claim.lean']))
        print('Checked',name,flush=True)
    if len(set(names)) != len(names) or len(names) != NAMES:
        raise SystemExit(f'Unexpected public declaration count {len(names)}')
    q = ''.join('import Missing.'+m+'\n' for m in MODULES)
    audit = run(['--stdin'], q + ''.join('#print axioms '+n+'\n' for n in names))
    require_ok(audit)
    print(audit.stdout,flush=True)
    for n in names:
        rx = "'" + re.escape(n) + r"' depends on axioms:\s*\[([^\]]+)\]"
        m = re.search(rx, audit.stdout)
        if f"'{n}' does not depend on any axioms" not in audit.stdout and (
            not m or not set(map(str.strip,m[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}):
            raise SystemExit('Unexpected dependencies for ' + n)
    for module, before, after, label in CONTROLS:
        src = sources[module]
        if src.count(before) != 1 or after == before:
            raise SystemExit('Review control ' + label)
        result = run(['--stdin'], src.replace(before,after))
        if result.returncode != 1 or 'error' not in result.stdout or any(
            word in result.stdout.lower() for word in ['unknown module','unexpected token','unknown identifier',
                'unknown constant', 'invalid field', 'heartbeat', 'out of memory','timeout']):
            raise SystemExit('Did not reject as intended: ' + label + '\n' + result.stdout[:450])
        print('Rejected',label,flush=True)
    print(f'{len(names)} public declarations audited. {len(CONTROLS)} negative controls rejected.')
