"""Replay the proofs for Which hill are you on? Adverse tests alter in-memory copies only."""
from pathlib import Path
from collections import defaultdict
import re
import os
from concurrent.futures import ThreadPoolExecutor
import subprocess

root = Path(__file__).resolve().parent
claims = root / 'WaterClaim.lean'
mods = sorted((root/'Water').glob('*.lean'))
assert (root/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.24.0'

def lean(code):
    return subprocess.run(['lake','env','lean','-DwarningAsError=true','--stdin'],input=code,
        cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)

def text(path):
    return path.read_text(encoding='utf-8')

def reject(msg):
    raise SystemExit(msg)

items,private = [],defaultdict(list)
for path in [claims,root/'Water.lean',*mods]:
    src = text(path)
    if re.search(r'\b(sorry|sorryAx|axiom|admit|unsafe|native_decide|run_tac|implemented_by|opaque)\b',src):
        reject('Unreviewed proof mechanism in '+path.name)
    ns=[]
    for line in src.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end '):
            if ns.pop()!=line.split()[1]: reject('Namespace in '+path.name)
        m = re.match(r"^(?:@\[[^]]+\] )?(private )?(theorem|lemma|def|abbrev|structure|instance|inductive) ([\w'.]+)",line)
        if m:
            name='.'.join(ns+[m[3]])
            if m[1]: private[path].append(name)
            else: items.append((m[2],name))
    if ns: reject('Open namespace in '+path.name)
names = [n for k,n in items]
counts = len(mods),sum(k in ('theorem','lemma') for k,_ in items),len(names),sum(map(len,private.values()))
print('Modules, public theorems, public declarations, private declarations',counts, flush=True)
if counts != (260,2150,2766,5) or len(names)!=len(set(names)):
    reject('Review the list of declarations.')
required = 'downhill reachable turning route_bound exact_if fixed_distance possible_passes finite_views recover estimate order choose_answers dial_reading checked_cut two_different_routes strict_budget distance_test sharp_distance marker physical_change fixed_movie all_survive spot_search disc_downhill best_trace movement fixed_area interrogate missed one_profile distinct_landscapes successful_profile same_walker along_the_walk two_more one_more_insufficient fixed_pair fixed_three just_add bare_and_full same_total full_map_with_error marked_with_error six_spots three_steps two_can_miss final_section five_spots three_can_miss crossing_pair_misses_length'
if any('WaterClaim.'+n not in names for n in required.split()):
    reject('Missing independent statement.')

changes = [
    ('wrong summit','800 - bestPass f := Down.total_descent h','801 - bestPass f := Down.total_descent h'),
    ('inclusive instead of strict','800 - bestPass f < r','800 - bestPass f ≤ r'),
    ('reverse exact crossing','r = 400 ∧ u ∈ A','r = 400 ∧ u ∉ A'),
    ('reverse exact descent','d = 400 ∧ u ∈ A','d = 400 ∧ u ∉ A'),
    ('higher depth guarantee','SameImages Wrap.box 800 1','SameImages Wrap.box 801 1'),
    ('flip floor correction','Detour.crosses f (bestPass f - δ)','Detour.crosses f (bestPass f + δ)'),
    ('charge atoms at pass','if h < bestPass f then','if h ≤ bestPass f then'),
    ('force crossing from infinite moment','f ground) ≠ ⊤) :','f ground) = ⊤) :'),
    ('finite exact reconstruction','hi : D.Infinite','hi : D.Finite'),
    ('cubic rate','|bestPass f - bestPass g| ≤ 2097152*π*L/(D.card:ℝ)^2','|bestPass f - bestPass g| ≤ 2097152*π*L/(D.card:ℝ)^3'),
    ('increase best coefficient','(4/π) := Water.best_coefficient','(5/π) := Water.best_coefficient'),
    ('change survey bound','< π*M/J w δ','< π*M/(2*J w δ)'),
    ('fewer readings','Probe.Resolves S F s (r n) (6*n)','Probe.Resolves S F s (r n) (5*n)'),
    ('reverse height gap','4*Hills.widths σ C (n+1) ∧','-4*Hills.widths σ C (n+1) ∧'),
    ("force every best descent to have finite length","(F → C) ∧ (D → C) ∧ (J → F ∧ D)","(F → C) ∧ (D → F) ∧ (J → F ∧ D)"),
    ("include the last finite crossing","u ∈ Ico (98:ℝ) (199/2)","u ∈ Icc (98:ℝ) (199/2)"),
    ("lower the certified cutoff","99.32937313:ℝ) 99.32937314","99.32937313:ℝ) 99.32937313"),
    ("identify the two routes","¬ (∃ X Y, Walk X Y ∧ Within (fun t => SixCases.landscape 98","(∃ X Y, Walk X Y ∧ Within (fun t => SixCases.landscape 98"),
    ("admit equality for a strict budget","800 - bestPass f < d :=","800 - bestPass f ≤ d :="),
    ("change bounded-length criterion","(400+e) R) ↔ Together.both f","(400+e) R) ↔ Thread.finiteAt f 400"),
    ("change logarithmic power","log (1/e))^((1:ℝ)/6)","log (1/e))^((1:ℝ)/4)"),
    ("reverse the signal","StrictMonoOn (fun u => SixCases.landscape u Fare.pin)","StrictAntiOn (fun u => SixCases.landscape u Fare.pin)"),
    ("linear instead of square root","C / max (√A) (Fare.slack e)","C / max A (Fare.slack e)"),
    ("shift the section reference","Movie.film t (x,y) = Movie.film 0 (x,y)","Movie.film t (x,y) = Movie.film 1 (x,y)"),
    ("require the unchanged frame","∃ t ∈ Ioo (0:ℝ) d, Movie.film t ≠ LocalView.reference ∧","∃ t ∈ Ioo (0:ℝ) d, Movie.film t = LocalView.reference ∧"),
    ("promise nineteen later heights","(Compass.after p).card ≤ 20","(Compass.after p).card ≤ 19"),
    ("silently change track direction","∃ r ∈ Ioo (0:ℝ) d, 0 < (p r).1","∃ r ∈ Ioo (0:ℝ) d, 0 < (p r).2"),
    ("recover the time instead of the setting","Compass.index t = Compass.index s) ∧","t = s) ∧"),
    ("agree on every hill everywhere","∃ q ∈ frame, Movie.film t q ≠ Movie.film s q","∀ q ∈ frame, Movie.film t q = Movie.film s q"),
    ("permit a walk below the pass","400 ≤ Movie.film t (X r,Y r)","399 ≤ Movie.film t (X r,Y r)"),
    ("reverse the remaining implication","(J → D) ↔","(D → J) ↔"),
    ("charge the walker exactly 400","∃ c < 400+d, Within (Movie.film t ∘ p) c","∃ c ≤ 400, Within (Movie.film t ∘ p) c"),
    ("reuse a fixed second position","(X (q z),Y (q z))","(X (q 0),Y (q 0))"),
    ("allow one of the readings below the line","400 ≤ z → 400 ≤ w →","400 ≤ z → 399 ≤ w →"),
    ("infer film time from just the pair","read z w = Compass.index t","read z w = t"),
    ("substitute agreement for a difference","∃ decode : ℝ → ℝ → ℝ, ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p","∃ decode : ℝ → ℝ → ℝ, ∀ t : ℝ, Movie.film t p = LocalView.reference p"),
    ("include the borderline in the last class","199/2 < Compass.index t ∧ 199/2 < decode z w","199/2 ≤ Compass.index t ∧ 199/2 ≤ decode z w"),
    ("repeat the first central probe","w := Movie.film t (y z,0)","w := Movie.film t (x,0)"),
    ("start with an unchanged point","∃ z < LocalView.reference p, ∀ x : ℝ,","∃ z : ℝ, z = LocalView.reference p ∧ ∀ x : ℝ,"),
    ("alter the shared first reply","Movie.film t p = z ∧ Movie.film s p = z ∧\n        (∀ y : ℝ, Movie.film t (x,y)","Movie.film t p = z ∧ Movie.film s p ≠ z ∧\n        (∀ y : ℝ, Movie.film t (x,y)"),
    ("require agreement everywhere on the map","∀ y : ℝ, Movie.film t (x,y) = Movie.film s (x,y)","∀ x' y : ℝ, Movie.film t (x',y) = Movie.film s (x',y)"),
    ("allow dry passage on both hills","400 ∉ floors (Movie.film s) :=\n  Track.one_fails hb","400 ∈ floors (Movie.film s) :=\n  Track.one_fails hb"),
    ("exclude equality in the circle rule","(16*a)^2+(16*b)^2 ≤ 1)","(16*a)^2+(16*b)^2 < 1)"),
    ("misplace the second observation","((k+Track.spacing)⁻¹,0)) b","((k-Track.spacing)⁻¹,0)) b"),
    ("repeat the middle reading for the third","let J := Movie.film t ((k-Track.spacing)⁻¹,0)","let J := Movie.film t (k⁻¹,0)"),
    ("demand the dial even on the blocked side","(199/2 < Compass.index t ∧ 199/2 < Track.tripleDial k H G J))","False)"),
    ("omit the requirement to hit both bumps","0 < A ∧ 0 < B ∧ 1 ≤ A+B","1 ≤ A+B"),
    ("ignore an exact hundred percent","0 < A ∧ 0 < B ∧ 1 ≤ A+B","0 < A ∧ 0 < B ∧ 1 < A+B"),
    ("assign equality to the wrong setting","Compass.index t = 199/2 ↔ 0 < A","Compass.index t = 99 ↔ 0 < A"),
    ("give the second point a full signal too","((k+Track.spacing)⁻¹,0)) = 0 :=","((k+Track.spacing)⁻¹,0)) = 1 :="),
    ("confuse a full signal with a missing one","Track.siteShare s k = 1 ∧ Track.siteShare s (k+Track.spacing) = 0","Track.siteShare s k = 0 ∧ Track.siteShare s (k+Track.spacing) = 1"),
    ("allow an error radius of zero","(ε : ℝ), 0 < ε → ∃ s r : ℝ","(ε : ℝ), 0 ≤ ε → ∃ s r : ℝ"),
    ("allow both noisy hills to be blocked","Water.Thread.finiteAt (Movie.film s) 400 ∧ 400 ∉ floors (Movie.film r)","400 ∉ floors (Movie.film s) ∧ 400 ∉ floors (Movie.film r)"),
    ("remove the gap on the crossing side","Compass.index t ≤ 199/2-m","Compass.index t ≤ 199/2"),
    ("use the exact rule for inexact heights","1+((m/4)*Real.smoothTransition (m/4))/2","1"),
    ("use the original six-site proof to claim five","A.card ≤ 6 ∧ (∀ q ∈ A","A.card ≤ 5 ∧ (∀ q ∈ A"),
    ("use the six heights to recover the time","readDial (fun q _ => Movie.film t q) = Compass.index t","readDial (fun q _ => Movie.film t q) = t"),
    ("keep six readings but remove the observed change","Movie.film t p ≠ LocalView.reference p →\n          readDial","Movie.film t p = LocalView.reference p →\n          readDial"),
    ("choose the third site using only the second reply","getDial z w (Movie.film t (c z w))","getDial z w (Movie.film t (c w w))"),
    ("replace the actual dial by the frame time","(Movie.film t (c z w)) = Compass.index t","(Movie.film t (c z w)) = t"),
    ("ask for a disagreement at the adaptive spot","Movie.film t (b (Movie.film t a)) = Movie.film s","Movie.film t (b (Movie.film t a)) ≠ Movie.film s"),
    ("rotate the uninformative column","(next (Movie.film t a),y) = Movie.film s (next (Movie.film s a),y)","(y,next (Movie.film t a)) = Movie.film s (y,next (Movie.film s a))"),
    ("use a changed height above the reference","z < LocalView.reference p, ∀ (a : Plane) (next : ℝ → ℝ)","z > LocalView.reference p, ∀ (a : Plane) (next : ℝ → ℝ)"),
    ("put the preliminary discrepancy outside the changing half","0 < p.1 ∧ ∃ z < LocalView.reference p, ∀ (a : Plane) (b : ℝ → Plane)","p.1 ≤ 0 ∧ ∃ z < LocalView.reference p, ∀ (a : Plane) (b : ℝ → Plane)"),
    ("claim four fixed marks","A.card ≤ 5 ∧ (∀ q ∈ A","A.card ≤ 4 ∧ (∀ q ∈ A"),
    ("recover time from five heights","decode (fun q _ => Movie.film t q) = Compass.index t","decode (fun q _ => Movie.film t q) = t"),
    ("use the five marks without a genuine change","Movie.film t p ≠ LocalView.reference p →\n          decode (fun q","Movie.film t p = LocalView.reference p →\n          decode (fun q"),
    ("assert the same changed height at the supplied point","Movie.film t p ≠ LocalView.reference p ∧ Movie.film s p ≠ LocalView.reference p","Movie.film t p = Movie.film s p ∧ Movie.film s p ≠ LocalView.reference p"),
    ("let the third location depend on a reply","Movie.film t c = Movie.film s c ∧ Compass.index t","Movie.film t (Movie.film t a,c.2) = Movie.film s (Movie.film s a,c.2) ∧ Compass.index t"),
    ("give one of these frames a dry path","Movie.film t c = Movie.film s c ∧ Compass.index t ≠ Compass.index s ∧\n        400 ∉","Movie.film t c = Movie.film s c ∧ Compass.index t ≠ Compass.index s ∧\n        400 ∈"),
    ("give both frames finite dry length","¬ Water.Thread.finiteAt (Movie.film t) 400 ∧ Water.Thread.finiteAt (Movie.film s) 400 :=","Water.Thread.finiteAt (Movie.film t) 400 ∧ Water.Thread.finiteAt (Movie.film s) 400 :="),
    ("deny the infinite-length continuous route","400 ∈ floors (Movie.film t) ∧ 400 ∈ floors (Movie.film s) ∧\n        ¬ Water.Thread.finiteAt","400 ∉ floors (Movie.film t) ∧ 400 ∈ floors (Movie.film s) ∧\n        ¬ Water.Thread.finiteAt"),
    ("compare the second cut with the first","Movie.film s ((k+Track.spacing)⁻¹,y)","Movie.film s (k⁻¹,y)"),
    ("replace the preliminary change by equal readings","Movie.film t p ≠ LocalView.reference p ∧\n      Movie.film s p ≠ LocalView.reference p ∧\n      (∀ y","Movie.film t p = Movie.film s p ∧\n      Movie.film s p ≠ LocalView.reference p ∧\n      (∀ y"),
    ("use any first frequency above 129","Track.Grid k → k⁻¹ < p.1/2 →","129 < k → k⁻¹ < p.1/2 →"),
]

def reject_wrong_types():
    src=text(claims)
    tests=src[:src.index('theorem ')].replace('namespace WaterClaim','namespace Controls')+'\n'
    snippets=list(re.finditer(r"(?m)^theorem .*(?:\n .*)*",src))
    blocks=[]
    for i,(label,old,new) in enumerate(changes):
        if src.count(old)!=1: reject('Test needs review: '+label)
        chunk, = [m for m in snippets if old in m[0]]
        if chunk.start()>src.index('open MountainPasses'): tests+='open MountainPasses\n'
        start=tests.count('\n')+1
        tests+=re.sub(r'^theorem \w+','theorem wrong'+str(i),chunk[0].replace(old,new))+'\n\n'
        blocks.append((start,tests.count('\n'),label))
    out=lean(tests+'end Controls\n')
    errors=[(int(n),msg.lower()) for n,msg in re.findall(r"(?m)^<stdin>:(\d+):\d+: error[^:]*: (.*)$",out.stdout)]
    if out.returncode!=1 or any('mismatch' not in msg for n,msg in errors):
        reject('Unexpected error in tests\n'+out.stdout[:3800])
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
    print('Checked',len(ns),'declarations through',ns[-1],flush=True)

if __name__=='__main__':
    subprocess.run(['lake','build','Water'],check=True,cwd=root)
    subprocess.run(['lake','env','lean','-DwarningAsError=true',claims.name],check=True,cwd=root)
    reject_wrong_types()
    for p,ns in private.items(): audit(text(p),ns)
    # Optional bounded parallelism. Every worker checks the same imports
    # and independent claims. Each public name belongs to exactly one batch.
    jobs = int(os.environ.get('WATER_AUDIT_JOBS','1'))
    if not 1 <= jobs <= 4: reject('Choose between one and four audit workers.')
    batches = [names[i::jobs] for i in range(jobs)]
    if sorted(n for batch in batches for n in batch) != sorted(names):
        reject('Incomplete axiom audit.')
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        checks = [pool.submit(audit,text(claims),batch) for batch in batches]
        for check in checks: check.result()
    print('Verified axiom lists for',len(names)+sum(map(len,private.values())),'declarations.')
    print('All requested checks passed.')
