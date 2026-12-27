"""Replay the statements, adverse readings and axiom audit.
Adapted from detours/lean/verify.py in the parent project.
"""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
claims = root / 'Claim.lean'
mods = sorted((root/'Climb').glob('*.lean'))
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
for path in [claims,root/'Climb.lean',*mods]:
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
if counts != (67,588,706) or len(names)!=len(set(names)):
    reject('Review the list of declarations.')
required = 'counts existence common every_price witnesses first second margin excluded extra arbitrary whole_interval limit partitions ascent optimumN straight simultaneous intervalN upperN tradeoff fee_optimum read_cap finite ceiling family hidden visible overspend keep_within between fixed_shape jets'
if any('ClimbClaim.'+n not in names for n in required.split()):
    reject('Missing independent statement.')

changes = [
    ('counts', '≤ b', '< b'),
    ('existence', '0 < l', '0 ≤ l'),
    ('common', 'survey A B', 'survey A A'),
    ('every_price', 'same A B', 'same B A'),
    ('witnesses', '4 415', '4 414'),
    ('witnesses', '5 400', '5 399'),
    ('first', '4.4:ℝ', '4.5:ℝ'),
    ('first', 'Icc (411:ℝ) 414', 'Icc (411:ℝ) 415'),
    ('first', 'least A', 'least B'),
    ('second', '4.7', '4.6'),
    ('second', 'least B', 'least A'),
    ('margin', '1/15', '1/10'),
    ('margin', '0 < l', 'l < 0'),
    ('excluded', '¬best', 'best'),
    ('extra', '0 < ε', '0 ≤ ε'),
    ('extra', 'b+ε', 'b'),
    ('extra', 'b-400', 'b-401'),
    ('arbitrary', 'least f 412 d', 'least f 400 d'),
    ('arbitrary', 'least g 412 e', 'least g 411 e'),
    ('arbitrary', 'K*d < e', 'K*e < d'),
    ('arbitrary', 'd ≤ 8.2', 'd ≤ 4'),
    ('arbitrary', '|f p-g p| < δ', 'f p = g p'),
    ('arbitrary', 'identical f g', 'identical f f'),
    ('whole_interval', 'Ioc (0:ℝ) 0.001', 'Icc (0:ℝ) 0.001'),
    ('whole_interval', 'Icc 412 (412+ε)', 'Icc 412 414'),
    ('whole_interval', '0.05/ε', '0.05/ε^2'),
    ('whole_interval', '2.5*ε', 'ε/2'),
    ('limit', '50.4/ε', '50.4'),
    ('limit', '412+ε', '412'),
    ('partitions', '0 d b', '0 d (b+1)'),
    ('ascent', '≤ b', '< b'),
    ('optimumN', '0 < l', '0 ≤ l'),
    ('straight', 'leastN euclidean g 412', 'leastN euclidean g 400'),
    ('simultaneous', 'leastN N f', 'leastN euclidean f'),
    ('simultaneous', 'K*d < e', 'K*e < d'),
    ('intervalN', '0.05/ε', '0.05/ε^2'),
    ('intervalN', '412+ε', '412+2*ε'),
    ('upperN', '2*N.norm 1 1', '2*N.norm 1 0'),
    ('tradeoff', 'a ≤ d +', 'a < d +'),
    ('tradeoff', '0 < ε', '0 ≤ ε'),
    ('fee_optimum', 'Monotone φ', 'Antitone φ'),
    ('read_cap', 'IsLUB', 'IsGLB'),
    ('read_cap', 'leastN N f w d', 'leastN N f (w+1) d'),
    ('finite', 'BddAbove', 'BddBelow'),
    ('ceiling', 'Icc (0:ℝ) R', 'Ici (0:ℝ)'),
    ('ceiling', 'ConcaveOn', 'ConvexOn'),
    ('family', '0.001', '0.1'),
    ('hidden', '0.01/ε', '0.01/ε^2'),
    ('visible', '6.2/ε', '6.2'),
    ('visible', '8.2 < d', '8.2 > d'),
    ('overspend', '0.03/ε^2', '0.03/ε^3'),
    ('overspend', '¬canN', 'canN'),
    ('keep_within', '0.12/ε^2', '0.12/ε'),
    ('keep_within', 'c ≤ 412+ε', 'c ≤ 412'),
    ('between', '6.2/ε', '6.2/ε^2'),
    ('fixed_shape', 'f - g = ε • H', 'f - g = H'),
    ('fixed_shape', '0.001', '0.01'),
    ('jets', '∀ j ≤ m', '∀ j ≤ m+1'),
    ('jets', 'R ≤ 0.01/ε', 'R ≤ 0.01'),
    ('jets', 'K*d < e', 'K*e < d'),
]

def reject_wrong_types():
    src=text(claims)
    tests=src[:src.index('theorem ')].replace('namespace ClimbClaim','namespace Controls')+'\n'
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
