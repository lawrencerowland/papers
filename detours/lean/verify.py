"""Replay the statements, adverse readings and axiom audit.
Adapted from which-hill/lean/check_water.py in the parent project.
"""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
claims = root / 'Claim.lean'
mods = sorted((root/'Detours').glob('*.lean'))
if (root/'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.24.0':
    raise SystemExit('Review toolchain.')

def lean(code,testing=False):
    return subprocess.run(['lake','env','lean','-DwarningAsError=true',
        *(['-DmaxErrors=500'] if testing else []),'--stdin'],input=code,
        cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)

def text(path):
    return path.read_text(encoding='utf-8')

def reject(msg):
    raise SystemExit(msg)

items = []
for path in [claims,root/'Detours.lean',*mods]:
    src = text(path)
    if re.search(r'\b(sorry|sorryAx|axiom|admit|unsafe|native_decide|run_tac|implemented_by|opaque|run_cmd|private|partial|extern)\b',src):
        reject('Unreviewed proof mechanism in '+path.name)
    ns=[]
    for line in src.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end '):
            if ns.pop()!=line.split()[1]: reject('Namespace in '+path.name)
        m = re.match(r"^(?:@\[[^]]+\] )?(private )?(theorem|lemma|def|abbrev|structure|instance|inductive) ([\w'.]+)",line)
        if m: items.append((m[2],'.'.join(ns+[m[3]])))
    if ns: reject('Open namespace in '+path.name)
names = [n for k,n in items]
counts = len(mods),sum(k in ('theorem','lemma') for k,_ in items),len(names)
print('Modules, theorem statements including Claim, declarations',counts,flush=True)
if counts != (158,861,1135) or len(names)!=len(set(names)):
    reject('Review the list of declarations.')
required = ('shortest rate two_sides below reversals all_targets any_hill two_hills '
            'alternate ranges derivatives middle gap harmonic single_point warning uniform catalogue template continuous_case whole_bands selected_floors prescribed same_positions chosen_curves spot_checks slow_failure actual_gradients dry_limit budget_limit decides still_ambiguous random_choices success_bound fair_guess count_drops dip_rate shorten_all both_rates same_walks bill_test all_dry all_heights_test priced_walk tradeoff price_limit priced_pair')
if any('DetourClaim.'+n not in names for n in required.split()):
    reject('Missing independent statement.')

changes = [
    ('priced_walk', 'd ≤ t', 't ≤ d'),
    ('priced_walk', 'b ≤ c', 'b < c'),
    ('priced_walk', '0 < l', '0 ≤ l'),
    ('tradeoff', 'd ≤ t ∧ c ≤ b', 'd ≤ t ∧ b ≤ c'),
    ('tradeoff', 'l < r', 'l ≤ r'),
    ('price_limit', 'b-(800-bestPass f)', 'b'),
    ('price_limit', '((l^((1:ℝ)/2))⁻¹)', 'l⁻¹'),
    ('price_limit', 'l⁻¹ + 1', 'l⁻¹'),
    ('priced_pair', 'C*(1+|R l|) < d', 'C*(1+|R l|) < b'),
    ('priced_pair', 'cheapest g l d b', 'cheapest f l d b'),
    ('priced_pair', 'd ≤ 264', 'd ≤ 1'),
    ('priced_pair', '∀ a ≤ 400', '∀ a ≥ 400'),
    ('all_dry', '264:ℝ', '1:ℝ'),
    ('all_dry', 'min (G k p) 400', 'min (G k p) 401'),
    ('all_dry', '∀ a ≤ 400', '∀ a ≥ 400'),
    ('all_dry', '¬ Last.feasible (G k) 400', 'Last.feasible (G k) 400'),
    ('all_dry', '∀ x : ℝ, ∀ᶠ k in atTop,', '∀ᶠ k in atTop, ∀ x : ℝ,'),
    ('all_dry', 'C*(1+|R δ|)', 'C/δ'),
    ('all_dry', 'C*(1+|R δ|) < everyDip (G k)', 'C*(1+|R δ|) < everyDip f'),
    ('all_heights_test', 'true) ≤ 1/2', 'true) < 1/2'),
    ('all_heights_test', '∀ᶠ k in atTop, μ', '∀ k : ℕ, μ'),
    ('all_heights_test', 'μ (reports M i (G k) false)', 'μ (reports M i (G k) true)'),
    ('same_walks', '267:ℝ', '1:ℝ'),
    ('same_walks', '¬ Last.feasible (G k) 400', 'Last.feasible (G k) 400'),
    ('same_walks', 'crosses (G k) a l', 'crosses (G k) (a+1) l'),
    ('same_walks', '400 ≤ G k (T.go t)', '400 < G k (T.go t)'),
    ('same_walks', 'C*(1+|R δ|) < everyDip (G k)', 'C*(1+|R δ|) < everyDip f'),
    ('same_walks', '∀ x : ℝ, ∀ᶠ k in atTop,', '∀ᶠ k in atTop, ∀ x : ℝ,'),
    ('same_walks', '∀ j ≤ m', '∀ j ≥ m'),
    ('bill_test', 'true) ≤ 1/2', 'true) < 1/2'),
    ('bill_test', '∀ᶠ k in atTop, μ', '∀ k : ℕ, μ'),
    ('bill_test', 'μ (returns M i (G k) false)', 'μ (returns M i (G k) true)'),
    ('count_drops', '800-bestPass f+δ', '800-bestPass f-δ'),
    ('count_drops', 'L f δ ≤ everyDip f δ', 'everyDip f δ ≤ L f δ'),
    ('dip_rate', 'δ^p * everyDip f δ', 'δ^p * everyDip f 1'),
    ('shorten_all', 'b+δ/2', 'b-δ/2'),
    ('shorten_all', 'r ≤ C / δ^(2*a)', 'r ≤ C * δ^(2*a)'),
    ('both_rates', 'L g δ ≤ everyDip g δ', 'everyDip g δ ≤ L g δ'),
    ('random_choices', '∀ᶠ k in atTop', '∀ k : ℕ'),
    ('random_choices', 'p < μ (returns M i (Last.hill 0) b ∩', 'p > μ (returns M i (Last.hill 0) b ∩'),
    ('random_choices', 'returns M i (G k) b', 'returns M i (G k) (!b)'),
    ('random_choices', '⋂ k ≥ N', '⋂ k ≤ N'),
    ('success_bound', 'true) ≤ 1/2', 'true) < 1/2'),
    ('success_bound', 'μ (returns M i g false) < 1/2', 'μ (returns M i g true) < 1/2'),
    ('success_bound', '∃ g, impassable B g', '∀ g, impassable B g'),
    ('fair_guess', 'id f b) = 1/2', 'id f b) = 1/3'),
    ('dry_limit', '∆ Water.Detour.dry', '∩ Water.Detour.dry'),
    ('dry_limit', 'Water.Detour.dry g s', 'Water.Detour.dry g (s+1)'),
    ('budget_limit', 's-r < a ∧ a ≤ s', 's < a ∧ a < s+r'),
    ('budget_limit', 'crosses g s d', 'crosses g s (2*d)'),
    ('decides', '400-r < a ∧ a ≤ 400', '400 < a ∧ a < 400+r'),
    ('decides', '∧ (b.2:ℝ) < r', '∧ (b.2:ℝ) < 1'),
    ('decides', '∃ D, crosses g 400 D', '∀ D, crosses g 400 D'),
    ('still_ambiguous', '400 ∉ floors g', '400 ∈ floors g'),
    ('still_ambiguous', 'matching M T X m ε d g', 'matching M Set.univ X m ε d g'),
    ('still_ambiguous', 'δ / B δ', 'δ * B δ'),
    ('actual_gradients', '∀ x : ℝ, ∀ᶠ k : ℕ in atTop,', '∀ᶠ k : ℕ in atTop, ∀ x : ℝ,'),
    ('actual_gradients', '‖ < ε', '‖ = 0'),
    ('actual_gradients', '∀ j ≤ m', '∀ j ≥ m'),
    ('actual_gradients', '400 ∉ floors (G k)', '400 ∈ floors (G k)'),
    ('slow_failure', 'δ / B δ', 'δ * B δ'),
    ('slow_failure', '∩ A i', '∩ (A i)ᶜ'),
    ('slow_failure', '(𝓝[>] 0) (𝓝 0)', '(𝓝[>] 0) (𝓝 1)'),
    ('chosen_curves', '(R i) η', '(R (i+1)) η'),
    ('chosen_curves', 'f = h ∘ Last.hill 0', 'f = Last.hill 0'),
    ('chosen_curves', '400 ∉ A', '400 ∈ A'),
    ('chosen_curves', 'g p = f p', 'g p ≠ f p'),
    ('spot_checks', '400 ∉ floors g', '400 ∈ floors g'),
    ('spot_checks', '∀ y, g (p.1,y)', '∀ y, g (y,p.1)'),
    ('spot_checks', 'L g δ / B δ', 'B δ / L g δ'),
    ('spot_checks', '∀ δ ≥ ε', '∀ δ > 0'),
    ('same_positions', 'then Nat.sqrt (i+1) else', 'then 1 else'),
    ('prescribed', 'atTop (𝓝 0)', 'atTop (𝓝 1)'),
    ('prescribed', 'closeAt f g (markAt (33+2*i)) 64', 'closeAt f g (markAt (33+2*i)) 1'),
    ('prescribed', 'if lead i then', 'if !(lead i) then'),
    ('prescribed', '(33+2*i+1)', '(33+2*i)'),
    ('prescribed', 'e i+12', 'e i'),
    ('whole_bands', 'atTop (𝓝 0)', 'atTop (𝓝 1)'),
    ('whole_bands', '8*b*L g δ', '8*b*L f δ'),
    ('whole_bands', 'markAt (i+33+1)', 'markAt (i+33+2)'),
    ('selected_floors', 'Ioo s t ∩ A i', 'Ioo s t ∩ (A i)ᶜ'),
    ('selected_floors', 'Ioo z 400 ∩ A i', 'Ioo z 400 ∪ A i'),
    ('selected_floors', '(400-w)) ∨', '(400-w)) ∧'),
    ('continuous_case', '400 ∉ floors', '400 ∈ floors'),
    ('continuous_case', '(Ioi 0)', '(Ici 0)'),
    ('continuous_case', 'Jump.separateOrders (h ∘ Last.raw 1) g', 'Jump.separateOrders g g'),
    ('uniform', '(1+η)*d', '(1-η)*d'),
    ('uniform', 'Jump.Control f K', 'Admissible f'),
    ('catalogue', 'h 400 = 400', 'h 400 = 401'),
    ('catalogue', 'C * L g δ < L (h ∘ f) δ ∨', 'C * L g δ < L (h ∘ f) δ ∧'),
    ('catalogue', 'ε ≤ |t-400|', '0 ≤ |t-400|'),
    ('template', 'Last.raw 1', 'Last.raw 0'),
    ('warning', '0 < u', '0 ≤ u'),
    ('warning', '∀ w > t', '∃ w > t'),
    ('warning', 'atTop', 'atBot'),
    ('shortest', 'bestPass f - δ', 'bestPass f + δ'),
    ('rate', '(𝓝 0)', '(𝓝 1)'),
    ('two_sides', 'Icc (bestPass f-r) (bestPass f+r)', 'Ico (bestPass f-r) (bestPass f)'),
    ('below', 'Ico (bestPass f-r) (bestPass f)', 'Icc (bestPass f-r) (bestPass f)'),
    ('below', '1 < β', '1 ≤ β'),
    ('reversals', 'ε ≤ |a-400|', '0 ≤ |a-400|'),
    ('reversals', 'overtakes g f', 'overtakes g g'),
    ('reversals', 'f (x,y) = g (x,y)', 'f (x,y) = g (y,x)'),
    ('reversals', 'X.Finite', 'X.Infinite'),
    ('all_targets', 'bestPass g = 400', 'bestPass g = 401'),
    ('all_targets', '265+6*F n', '265+5*F n'),
    ('any_hill', '74 * L f', '1 * L f'),
    ('two_hills', 'blocked (exhibit i)', '400 ∈ floors (exhibit i)'),
    ('alternate', '2*k-1', '2*k+1'),
    ('ranges', '≤ T.r j', '≤ T.r i'),
    ('derivatives', '(-(T.r i)⁻¹)', '((T.r i)⁻¹)'),
    ('middle', '∃ k, source', '∀ k, source'),
    ('gap', 'T.z k < predicted', 'T.z k ≥ predicted'),
    ('single_point', '|a+c-2*b| / 4', '|a+c-2*b| / 2'),
    ('harmonic', '2/(1/T.r i + 1/T.r j)', '(T.r i + T.r j)/2'),
]

def reject_wrong_types():
    src=text(claims)
    tests=src[:src.index('theorem ')].replace('namespace DetourClaim','namespace Controls')+'\n'
    snippets=list(re.finditer(r"(?m)^theorem .*(?:\n .*)*",src))
    blocks=[]
    for i,(label,old,new) in enumerate(changes):
        chunk, = [m for m in snippets if m[0].startswith('theorem '+label+' ')]
        statement,proof=chunk[0].split(':=',1)
        if old not in statement: reject('Test needs review: '+label)
        start=tests.count('\n')+1
        tests+=re.sub(r'^theorem \w+','theorem wrong'+str(i),statement.replace(old,new)+':='+proof)+'\n\n'
        blocks.append((start,tests.count('\n'),label+' '+old+' → '+new))
    out=lean(tests+'end Controls\n',testing=True)
    errors=[(int(n),msg.lower()) for n,msg in re.findall(r"(?m)^<stdin>:(\d+):\d+: error[^:]*: (.*)$",out.stdout)]
    if out.returncode!=1 or 'maximum number of errors' in out.stdout or any('mismatch' not in msg for n,msg in errors):
        reject('Unexpected error in tests\n'+str(errors)+'\n'+out.stdout[:900])
    for a,b,label in blocks:
        if not any(a<=n<=b for n,_ in errors): reject('Missing expected rejection for '+label+'\n'+out.stdout[-1250:])
        print('Rejected',label)
    print('Negative controls passed',len(blocks),flush=True)

def audit(source,ns):
    out=lean(source+'\n'+''.join('#print axioms '+n+'\n' for n in ns))
    if out.returncode: reject('\n'.join(x for x in out.stdout.splitlines() if 'error' in x)[:2500] or out.stdout[-1000:])
    report = re.sub(r"'_private\._stdin\.\d+\.","'",out.stdout)
    allowed={'propext','Classical.choice','Quot.sound'}
    for n in ns:
        p=re.search(r"'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]+)\]",report)
        if ("'"+n+"' does not depend on any axioms") not in report:
            if not p or not {x.strip() for x in p[1].split(',')} <= allowed:
                reject('Unexpected axiom report for '+n)
    print('Checked',len(ns),'axiom reports. Allowed only',sorted(allowed),flush=True)

if __name__=='__main__':
    subprocess.run(['lake','build'],check=True,cwd=root)
    subprocess.run(['lake','env','lean','-DwarningAsError=true',claims.name],check=True,cwd=root)
    reject_wrong_types()
    audit(text(claims),names)
    print('All requested checks passed.')
