"""Rebuild the examples and inverse theorem, audit their proofs, and reject deliberate errors.

Python 3, Lean 4 and the pinned mathlib are the only dependencies.
The negative controls edit temporary in-memory copies of the sources.
"""
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
files = [root / 'TwoSummits.lean', *sorted((root / 'Paired').glob('*.lean')), root / 'Paired.lean']
src = {p.stem: p.read_text(encoding='utf-8') for p in files}
names = []
src['Claim'] = (root / 'Claim.lean').read_text(encoding='utf-8')
for path in files + [root / 'Claim.lean']:
    name = path.stem
    source = src[name]
    if re.search(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b', source):
        raise SystemExit('Unreviewed proof mechanism in ' + path.name)
    # Qualified names include nested namespaces and primed identifiers.
    ns = []
    for line in source.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end '):
            if ns.pop() != line.split()[1]:
                raise SystemExit('Check namespace in ' + name)
        match = re.match(r"^(?:@\[.+?\] )?(theorem|def|structure|abbrev|inductive) ([\w'.]+)", line)
        if match:
            names.append((match[1], '.'.join(ns + [match[2]])))
    if ns:
        raise SystemExit('Unclosed namespace in ' + name)
decls = [n for _, n in names]
n_theorems = sum(k == 'theorem' for k, _ in names)
if (n_theorems, len(decls), len(set(decls))) != (671, 835, 835):
    raise SystemExit(f'Review the declaration list, {n_theorems} theorems in {len(decls)} declarations')
for prefix, required in {
    'TwoSummits': 'smooth same_sky summits only_two best_floor same_parallel least_descent '
                  'same_picture first_contact same_front no_higher_pixel separate_pixels visible_peaks example_pair',
    'Paired': 'two_records smooth rim interior skyline only_two best_floor exact_budgets conditional_law '
              'joint_law height_law first_contact same_front same_picture visible_peaks covered '
              'energy_deficit same_mean changed_law blend_floor blend_descent blend_view '
              'possible_heights inverse_theorem realise exact_three uncountable_choices '
              'neighbourhood_choices divergent_trace fixed_family reference_critical '
              'Sard.critical_values Third.third_columns Third.third_pass Third.third_budget'
}.items():
    if any(prefix + '.' + n not in decls for n in required.split()):
        raise SystemExit('Missing statement in ' + prefix)

subprocess.run(['lake', 'build'], check=True, cwd=root)
subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', 'Claim.lean'], check=True, cwd=root)

def lean(text):
    return subprocess.run(['lake', 'env', 'lean', '--stdin'], input=text, cwd=root,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

a = lean("import Paired\n" + "".join(f"#print axioms {n}\n" for n in decls))
print(a.stdout)
a.check_returncode()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for n in decls:
    m = re.search(r"'" + re.escape(n) + r"' depends on axioms:\s*\[([^\]]+)\]", a.stdout)
    none = f"'{n}' does not depend on any axioms" in a.stdout
    if not none and (not m or not {x.strip() for x in m[1].split(',')} <= allowed):
        raise SystemExit('Unexpected dependency report for ' + n)

controls = [
    ('TwoSummits', 'x*y*(3-y^2)', 'x*y*(2-y^2)'),
    ('TwoSummits', 'c+d+e ≤ L := by', 'c+d-e ≤ L := by'),
    ('TwoSummits', '(-1-A)/(F-1) < (1-A)/(F+1)', '(-1-A)/(F-1) > (1-A)/(F+1)'),
    ('TwoSummits', '(∀ E ≤ H, picture H c d 0 0 3 E = picture H c d k 0 3 E)',
     '(∀ E ≤ H, picture H c d 0 0 3 E = picture H c d k 0 4 E)'),
    ('TwoSummits', '440/1000 ≤ L', '430/1000 ≤ L'),
    ('Geometry', 'IsGreatest (height deep x \'\' strip) (profile x)', 'IsGreatest (height deep x \'\' strip) (profile x + 1)'),
    ('Law', 'mass (height true x) s (5/4) (15/8) := by', 'mass (height true x) s (5/4) (14/8) := by'),
    ('Walking', '440 ≤ L', '439 ≤ L'),
    ('Camera', 'k*z + 6 ≤ 800', 'k*z + 60 ≤ 800'),
    ('Moments', 'energy (blend t) < energy (surface false)', 'energy (blend t) > energy (surface false)'),
    ('Bridge', '90 + 350*t ≤ L', '90 + 340*t ≤ L'),
    ('Claim', '350 ≤ L := by', '351 ≤ L := by'),
    ('Claim', 'choices μ = S ∧ ∃ F', 'choices μ = ∅ ∧ ∃ F'),
    ('Claim', 'Icc (3:ℝ) 4', 'Icc (3:ℝ) 5'),
    ('Claim', 'surveyed (surface false) = {360,710,720}', 'surveyed (surface false) = {360,710}'),
    ('Claim', '¬ (choices μ).Countable', '(choices μ).Countable'),
    ('DigitCover', '350 / 2^(n*(n+3)/2)', '350 / 2^(n*(n+1)/2)'),
    ('Columns', '3 * mass (B.flat x) E 0 B.L', '2 * mass (B.flat x) E 0 B.L'),
    ('Restore', 'move (1,1/2) = (1,1)', 'move (1,1/2) = (1,3/4)'),
    ('Three', 'choices Third.lawA = {360,710,720}', 'choices Third.lawA = {360,710}'),
]
for module, old, new in controls:
    source = src[module]
    if source.count(old) != 1:
        raise SystemExit('Check the intended control edit for ' + old)
    fail = lean(source.replace(old, new))
    msg = fail.stdout.lower()
    if (fail.returncode != 1 or 'error:' not in msg or
            any(token in msg for token in ['timeout', 'unknown identifier', 'unexpected token',
                                           'unknown module', 'failed to synthesize', 'unknown constant']) or
            not any(token in msg for token in ['unsolved goals', 'type mismatch', 'linarith failed',
                                              'rewrite` failed', 'failed to find a contradiction'])):
        raise SystemExit('Control needs review for ' + module + '\n' + fail.stdout[-1400:])
    print('Rejected in', module, new.splitlines()[0])
print(f'Checked {n_theorems} theorems and {len(decls)-n_theorems} other declarations.')
print(f'Passed {len(decls)} dependency checks and {len(controls)} negative controls.')
