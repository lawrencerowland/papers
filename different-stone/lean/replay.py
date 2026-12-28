"""Clean build, axiom inventory, kernel replay, and statement-change controls.
Requires Python >=3.10 and Mathlib v4.8.0 in Lean's search path. No downloads.
"""
from __future__ import annotations
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = '9e308f5df50306c56990253c366fbf9bccff43fa'
BASE = {
    'lean/IVBase.lean': '50e4895eaeae65f8aea6783bc736ad84ea99b713e3270138bdffa92c9e63e447',
    'lean/whose-necessity/Scott.lean': '39a6bb3607f335e3a0749549b8dbb4162b24e051853b750b628352621d82a3f5',
    'lean/whose-necessity/Qualities.lean': 'ebad0dd2ab38d3466d701f67047140c91203b51c7894c9eb8d538f3bd2a2f444',
    'lean/whose-necessity/Calibration.lean': 'd95cb36c7d58c562a1cf468e697714664385ad94548bb915d24596470aa43569',
    'lean/whose-necessity/Stranger.lean': '2de05dbd58531b87adf8f1c086202a59947272fa6335d2a16c35f33638e1c604',
    'lean/whose-necessity/Indicators.lean': '98113c4f0ca6cae6a1412fd5fca0e12a236613b6fb691889e799d63e4b2df62b',
    'lean/whose-necessity/Closure.lean': '26346e3188bc6fcbef4be6231b0e8926aa560cc9620802d9171375b4ae229770',
    'lean/whose-necessity/Assembly.lean': '4c22098a78efa8f1b3828b6e6f47e7f181f3f3e554e21c1372cdb59bc1c3fa72',
    'lean/whose-necessity/Bench.lean': 'be8055bd5edd38a4df33850dd3dc42451c7fd322aec9e5b999364606fbe1c1ad',
    'lean/whose-necessity/Minimal.lean': 'b1df74effabe0367b6c998bc370bb04480a6dbdbc44f38389ea857d269ecc43d',
    'lean/whose-necessity/Range.lean': 'c3a15a1435e5321f92f2cd1ff5909d1fc2ad8d03f9ed8d446a0781b510fa7ffb',
    'lean/whose-necessity/NoFavour.lean': '538f7967a0a7d764384baf1ad843486db07502ec50de1051bae7fb82022d2606',
    'lean/whose-necessity/Decisions.lean': 'fde935d8d05bff46b3909c0f155fc18b76380585eafbd685bdc48b1e544b2775',
    'lean/whose-necessity/Instrument.lean': 'dae71221c2e888fd8f05b306c0b9ff3c8f41c10d7010246f92d23d78a401b13b',
}
TRAYS = 'Isolation Parity Instruments Rotors Dial Slices Palette Donors Legs Rigidity Three Minimum Steps Worlds Solo Costs Square Attain Tally Bins Mass Merge TwoBins Shift Ranks FiniteReaders Button Finitary Comparison Tape'.split()
LAMPS = 'AdaDisplay Weight MenuPrice Faces Contacts'.split()
USES_PAPERS = set('Instruments Rotors Dial Worlds AdaDisplay MenuPrice Contacts FiniteReaders Button Comparison Tape'.split())
CHANGES = {
    'bags': ('+ 1 ≤', '+ 2 ≤'),
    'totals': ('2 * B', 'B'),
    'terms': ('≤', '<'),
    'binstrict': ('< (q+1)', '≤ (q+1)'),
    'unary': ('Flag', '¬Flag'),
    'tapes': (' k = glass', ' k ≠ glass'),
    'cross': (' l = Tape', ' l ≠ Tape'),
    'comparison': ('g = f', 'g ≠ f'),
    'vacancy': ('¬HasEssence', 'HasEssence'),
    'one': ('≤ 2 * B.card', '< 2 * B.card'),
    'square': ('q * q', 'q * q + 1'),
    'construction': ('B.card = q*q', 'B.card = q*q+1'),
    'isolation': ('≤ S.card', '< S.card'),
    'trays': ('2 * (T i).card', '(T i).card'),
    'union': ('S.card =', 'S.card <'),
    'alphabet': ('q+1', 'q+2'),
    'signs': ('2 * (negative', '(negative'),
    'flip': ('= -m w', '= m w'),
    'strict': ('< (q+1)', '≤ (q+1)'),
    'roster': ('≤', '<'),
    'pooled': ('¬HasEssence', 'HasEssence'),
    'meetings': ('Flag', '¬Flag'),
    'worlds': ('≤', '<'),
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
        need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b',text),source)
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


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument('--papers',type=Path,help=f'papers repository root, revision {PIN}')
    g.add_argument('--core',action='store_true',help='only the independent mathematics')
    opt=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='stone-check-') as path:
        d=Path(path).resolve()
        version=run(d,'lean','--version').strip()
        print(version,flush=True)
        need('version 4.8.0,' in version,'Use Lean 4.8.0 with Mathlib v4.8.0')
        order=[]
        if opt.papers:
            for rel,sha in BASE.items():
                base=opt.papers/rel
                need(hashlib.sha256(base.read_bytes()).hexdigest()==sha, str(base)+' differs from '+PIN)
                build(d,base,False)
                order.append(base.stem)
        counts=[]
        for files in [TRAYS,LAMPS]:
            n=0
            for stem in files:
                if opt.core and stem in USES_PAPERS:
                    continue
                n+=build(d,ROOT/'src'/(stem+'.lean'),True)
                order.append(stem)
            counts.append(n)
        print('New named theorems, trays and lamps respectively:',*counts,flush=True)
        print(run(d,'lean','--run',str(ROOT/'Replay.lean'),*order).strip(),flush=True)
        tested=control(d,'Claims.lean')
        if opt.papers:
            tested.update(control(d,'InstallationClaims.lean'))
            need(tested==set(CHANGES),tested)
        else:
            need(len(tested)==14,tested)
        print('All requested checks passed.')


if __name__=='__main__':
    main()
