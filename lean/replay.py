"""Replay the local proofs without third-party Python packages or Lean libraries."""
import argparse
from collections import Counter
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
REPORT = re.compile(r"'(\S+)' (?:depends on axioms: \[(.+)\]|does not depend on any axioms)")
ALLOWED = {'propext', 'Quot.sound'}


def require(test, msg):
    if not test:
        raise ValueError(msg)


def read_module(name, code, entries):
    scope = entries[0]['declaration'].split('.')[0]
    body = re.sub(r'/\-.*?\-/|--[^\n]*', '', code, flags=re.S)
    require(re.findall(r'^namespace (\S+)$', code, re.M) == [scope], name+' namespace')
    require(not re.search(r'\b(?:axiom|axioms?\s+:|sorry|admit|unsafe|opaque|partial|noncomputable|sorryAx)\b|Classical\.choice|set_option|implemented_by|#eval|#run', body),
            'excluded marker in '+name)
    items = []
    for i, line in enumerate(code.splitlines(), 1):
        m = re.match(r'^(def|abbrev|theorem|structure|inductive) (\S+)', line)
        if m:
            items.append((str(i), m[1], scope+'.'+m[2]))
    require(items and items == [(r['line'], r['kind'], r['declaration']) for r in entries],
            name+' declaration index changed')
    require(re.findall(r'^#print axioms (\S+)$', code, re.M) == [x[2] for x in items],
            name+' missing or unexpected dependency report')


def check_output(text, entries, version):
    lines = [line for line in text.splitlines() if line.strip()]
    require(len(lines) == len(entries), 'output length mismatch\n'+text[:2000])
    for line, item in zip(lines, entries):
        m = REPORT.fullmatch(line)
        require(m and m[1] == item['declaration'], 'unexpected output '+line)
        used = set(m[2].split(', ')) if m[2] else set()
        require(used <= ALLOWED and (','.join(sorted(used)) or '-') == item[version],
                'dependency mismatch '+line)


def build(name, code, root, env):
    (root / (name+'.lean')).write_text(code, encoding='utf8')
    return subprocess.run(['lean', '--trust=0', '-o', name+'.olean', name+'.lean'],
                          cwd=root, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fresh', action='store_true', help='also run leanchecker in Lean 4.33.1')
    ap.add_argument('--controls', action='store_true', help='also reject altered copies')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('paper', choices=['whose-necessity', 'who-is-speaking'])
    args = ap.parse_args()
    first = args.paper == 'whose-necessity'
    here = BASE / args.paper
    inventory = (16, 294, 168) if first else (78, 624, 409)
    combined = 'WhoseNecessity' if first else 'DepthAndMeaning'
    with (here / 'declarations.tsv').open(encoding='utf8') as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    modules = list(dict.fromkeys(r['module'] for r in rows))
    require(rows and len(rows) == len(set(r['declaration'] for r in rows)), 'bad index')
    sources = {f.stem: f for f in here.glob('*.lean')}
    require('IVBase' not in sources, 'shared module shadowed')
    sources['IVBase'] = BASE / 'IVBase.lean'
    require(set(sources) == set(modules), 'module inventory')
    require((len(modules), len(rows), sum(r['kind']=='theorem' for r in rows)) == inventory, 'unexpected source inventory')
    full = subprocess.check_output(['lean', '--version'], text=True).strip()
    print(full, flush=True)
    version = re.search(r'version ([0-9.]+),', full)[1]
    require(version in ('4.8.0', '4.33.1'), 'Use Lean 4.8.0 or 4.33.1')
    require(not args.fresh or version == '4.33.1', '--fresh requires 4.33.1')
    codes = {}
    done = {'Init'}
    entries = {m:[r for r in rows if r['module'] == m] for m in modules}
    with TemporaryDirectory(prefix=args.paper+'-') as tmp:
        root = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in modules:
            code = sources[name].read_text(encoding='utf8')
            codes[name] = code
            read_module(name, code, entries[name])
            imports = re.findall(r'^import (\S+)$', code, re.M)
            require(imports and set(imports) <= done, 'unexpected import '+name)
            proc = build(name, code, root, env)
            require(proc.returncode == 0, 'failure in '+name+'\n'+proc.stdout[:2500])
            check_output(proc.stdout, entries[name], version)
            done.add(name)
            print(name, len(entries[name]), hashlib.sha256(code.encode()).hexdigest()[:16], flush=True)
            if args.verbose:
                print(proc.stdout, end='')
        claim = (here / 'checks' / 'Claim.lean').read_text(encoding='utf8')
        proc = build('Claim', claim, root, env)
        require(not proc.returncode and not proc.stdout.strip(), 'Claim.lean failed\n'+proc.stdout)
        print(len(modules), 'modules,', len(rows), 'declarations,',
              sum(r['kind']=='theorem' for r in rows), 'theorems')
        print('Dependencies', dict(Counter(r[version] for r in rows)), flush=True)
        print('No Classical.choice, sorryAx, extra axioms or missing reports.', flush=True)
        if args.fresh:
            proc = build(combined, ''.join('import '+m+'\n' for m in modules), root, env)
            require(not proc.returncode and not proc.stdout.strip(), 'import failed\n'+proc.stdout)
            p = subprocess.run(['leanchecker','--fresh','-v',combined], cwd=root,
                               env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(p.stdout.replace(tmp, '<fresh>'), end='')
            require(p.returncode == 0, 'failed fresh kernel replay')
            print('Fresh kernel replay passed.', flush=True)
        if args.controls and not first:
            import sys
            sys.dont_write_bytecode = True
            from speaker_controls import controls as check_speaker
            check_speaker(codes, entries, read_module, check_output, build, root, env, version)
        if args.controls and first:
            # Alter only these temporary copies. Keep all names and environments intact.
            controls = [
                ('wrong holder', 'Paper', 'false => Ada | true => Ben', 'false => Ada | true => Ada'),
                ('absent is present', 'Paper', 'Turn i v ≠ blue', 'Turn i v ≠ red'),
                ('reverse the exchange', 'Indicators', '| Ben, near => red', '| Ben, far => red'),
                ('hide the stripe', 'Instrument', '(Hue x w,Filter x)', '(Hue x w,false)'),
                ('ignore absence in the conditional', 'Paper', '∀ v, E i v → X i v', '∀ v, X i v'),
                ('drop the identity condition', 'Paper', 'y = x ∧ u = w', 'True ∧ u = w')]
            for label, name, old, new in controls:
                require(codes[name].count(old) == 1, 'control not unique: '+label)
                proc = build('Bad'+name, codes[name].replace(old,new), root, env)
                require(proc.returncode != 0 and 'error' in proc.stdout and
                        'unknown module' not in proc.stdout, 'failed control: '+label)
                print('Rejected altered proof:', label)
            code = codes['Paper'].replace('  (k b i a).mpr p', '  by sorry')
            try:
                read_module('Paper', code, entries['Paper'])
            except ValueError as err:
                require('excluded marker' in str(err), 'wrong control')
                print('Rejected placeholder.')
            else:
                raise ValueError('missed placeholder')
    print('PASS')


if __name__ == '__main__':
    run()
