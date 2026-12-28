"""Replay the statements, adverse readings and axiom audit.
Adapted from climb-prices/lean/verify.py in the parent project.
"""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
claims = root / 'Claim.lean'
mods = sorted((root/'Certificate').glob('*.lean'))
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
for path in [claims,root/'Certificate.lean',*mods]:
    src = text(path)
    if re.search(r'\b(sorry|sorryAx|axiom|admit|unsafe|native_decide|run_tac|implemented_by|opaque|run_cmd|private|partial|extern|ofReduceBool|ofReduceNat)\b',src):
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
if counts != (56,422,594) or len(names)!=len(set(names)):
    reject('Review the list of declarations.')
required = 'exact_risk needed one_reading sequence worst planner range walk criterion countable growth lower_order sites two_tests presets measured preset_display adaptive paired'
if any('RouteClaim.'+n not in names for n in required.split()):
    reject('Missing independent statement.')

changes = [
    ('exact_risk', 'R*d i < M', 'R*d i ≤ M'),
    ('exact_risk', 'l i ≤ b', 'l i < b'),
    ('exact_risk', 'b < u j', 'b ≤ u j'),
    ('needed', '(policy u).card', '(policy l).card'),
    ('needed', 'b ∉ after', 'b ∈ after'),
    ('one_reading', 'IsLeast', 'IsGreatest'),
    ('one_reading', 'exclusive S d l u M R i', 'block S d l u M R i'),
    ('sequence', 'R M Q', 'R (2*M) Q'),
    ('sequence', '(Q.map w).sum ≤', '(Q.map w).sum <'),
    ('sequence', 'l i + w i', 'l i + 2*w i'),
    ('worst', 'IsLUB', 'IsGreatest'),
    ('worst', 'm*R^k < M', 'm*R^k ≤ M'),
    ('worst', '2*α*', 'α*'),
    ('worst', 'M/R^(i+1)', 'M/R^i'),
    ('planner', 'k < 2^t', 'k ≤ 2^t'),
    ('planner', 'b ∉ sweep', 'b ∈ sweep'),
    ('range', '4*α*', '2*α*'),
    ('range', '2*α*M', '0*α*M'),
    ('walk', 'Drift N h g (2*β)', 'Drift N h g (3*β)'),
    ('walk', 'T b ∧', 'T (b-1) ∧'),
    ('walk', 'U b →', 'U (b+1) →'),
    ('criterion', 'b < 800', 'b ≤ 800'),
    ('criterion', 'NearbyLengths N f b', 'NearbyLengths N f (b+1)'),
    ('countable', '(2*v)', 'v'),
    ('countable', 'E.Countable', 'E.Finite'),
    ('growth', 'b < 412+c', 'b ≤ 412+c'),
    ('growth', '1.6*n', '1.7*n'),
    ('lower_order', '412+κ*α', '412+κ'),
    ('lower_order', 'κ*α ≤', 'κ ≤'),
    ('sites', 'A.Finite', 'A.Countable'),
    ('sites', 'R*(2*N.diag) < e', 'R*(2*N.diag) < e-1'),
    ('sites', 'g p = f p', 'g p = f p+1'),
    ('two_tests', '(R-1)*L', '(R-1)*L/2'),
    ('two_tests', 'x.2 ≤ b', 'x.2 < b'),
    ('presets', '(v/c)^n', '(v/c)^(n+1)'),
    ('measured', 'AllClimbs F b α R', 'AllClimbs F b (α/2) R'),
    ('preset_display', '5.4:ℝ', '5.5:ℝ'),
    ('adaptive', '1.11', '1.10'),
    ('paired', '0.08/9^n', '0.08/8^n'),
    ('paired', 'Adversary.log P G n', 'Adversary.log P G (n+1)')
]

def reject_wrong_types():
    src=text(claims)
    tests=src[:src.index('theorem ')].replace('namespace RouteClaim','namespace Controls')+'\n'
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
    subprocess.run(['python3',str(root/'cases.py')],check=True,cwd=root)
    print('All requested checks passed.')
