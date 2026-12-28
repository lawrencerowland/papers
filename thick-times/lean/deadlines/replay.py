"""Clean build, axiom inventory, kernel replay, and statement-change controls.
Requires Python >=3.10 and Mathlib v4.8.0 in Lean's search path. No downloads.
"""
from __future__ import annotations
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
import hashlib
import sys
UPSTREAM = ["Words","TimeSet","Delays","DynamicalSystems","Counterexample","Statement"]
HASHES = {
  "Replay.lean": "1e12378729b2026f37bce6cb6b60629787f067cd2601185885079fd48a3e9995",
  "src/Counterexample.lean": "ec6e5a1bdd9dc8b93487c80a12785e0b27a901655b833f177e617602e12d709b",
  "src/Delays.lean": "ea146c0b9cde8b244d5a25ab833688eda34791d027deddad764664a8a2a4e0d3",
  "src/DynamicalSystems.lean": "7ed8560c8a62955360f8a76afacfe068f50609875001c1abcb62029cce917e64",
  "src/Statement.lean": "302dcb860ea21c9114a0a321aeafc12d96a0a99a437943808415d922cf8e4d93",
  "src/TimeSet.lean": "3e6a834a620f9d7346f3420f3cc8ef0d92af9008268907462cf82e49435e3326",
  "src/Words.lean": "5121d3f20f090a48a4de0111f58fc1a0cccaea4f431af17978366fe5b154b42e"
}
ORDER = ["Shorten","OneCompact","SigmaAndCompact","Deadlines","Windows","StrongPartition"]
CHANGES = {
  "target": [
    "timed target",
    "timed targetᶜ"
  ],
  "sigma": [
    "sigmaAllowed A",
    "sigmaAllowed Aᶜ"
  ],
  "timed": [
    "timed A",
    "timed Aᶜ"
  ],
  "hit": [
    "DynamicallyThick A",
    "DynamicallyThick Aᶜ"
  ],
  "repair": [
    "repair A S h k",
    "repair S A h k"
  ],
  "choice": [
    "∪",
    "∩"
  ],
  "split": [
    "CompactDescription (G n)",
    "CompactDescription (G n)ᶜ"
  ],
  "thinning": [
    "band d J",
    "band d Jᶜ"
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


def main():
    with tempfile.TemporaryDirectory(prefix='deadline-') as path:
        d=Path(path).resolve()
        version=run(d,'lean','--version').strip()
        print(version,flush=True)
        need('version 4.8.0,' in version,'Use Lean 4.8.0 with Mathlib v4.8.0')
        need(set(ORDER)=={s.stem for s in (ROOT/'src').glob("*.lean")},ORDER)
        need(len(sys.argv) == 2, 'Please give the unpacked Thick-times directory as the only argument.')
        base = Path(sys.argv[1]).resolve()
        for name, digest in HASHES.items():
            need(hashlib.sha256((base/name).read_bytes()).hexdigest()==digest,name)
        print("Required Thick-times sources and replay code verified.")
        n0=sum(build(d,base/'src'/(stem+'.lean'),True) for stem in UPSTREAM)
        print('Base theorems audited:',n0,flush=True)
        n=sum(build(d,ROOT/'src'/(stem+'.lean'),True) for stem in ORDER)
        print('Named theorems audited:',n,flush=True)
        print(run(d,'lean','--run',str(base/'Replay.lean'),*UPSTREAM,*ORDER).strip(),flush=True)
        tested=control(d,'Claims.lean')
        need(tested==set(CHANGES),tested)
        print('All requested checks passed.')


if __name__=='__main__':
    main()
