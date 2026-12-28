"""Rebuild the shared results, finite sums, grids and polynomial extension. No downloads."""
import hashlib, json, runpy, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
shared = root.parents[1]/'last-intersection'/'lean'/'src'
original = runpy.run_path(str(root/'replay.py'))
build, need, run, control = [original[k] for k in ('build','need','run','control')]
later = ["Offsets","SameOrigin","Extension","PolynomialInput","LastBlock","ChooseRows","Closure"]
grids = ["Samples","Translate","Arrays","Grids"]
groups = [(shared, original['EARLIER'],65),(root/'src',original['ORDER'],168),(root/'grid', grids,22),(root/'closure',later,30)]
expected = {
    "Blocks.lean": "01881655f7832024b744f6f1642083da778f175fd4237310480a1b5cbd129aad",
    "Dynamics.lean": "9bfad64dd788ef7db7216736b22b4d117cf4d683acf28e4ab4012a7a5d7234be",
    "FamiliesOfSets.lean": "f5fd7dfbe4023c984ae6ee39d162b807fc30da5cc1b44c1bccaa25fd92e86272",
    "FamilyConclusion.lean": "8ea216d9ce6ca21fe7928793d7c06b8763b7a26a137474a31f7fff95aeb3cbb4",
    "Greedy.lean": "da47d8a649053e23ecb55f7bd1c9d63ea3c4682d0ba35071d922063ab8b8c4b4",
    "Growth.lean": "eacdb380bb46655498fbd0c83f81cb35460714784ae6b43ff493021273dc9709",
    "History.lean": "61c41c45544d5a6747f83e063ca108c8c56f9f375906332447164b8137820882",
    "Idempotence.lean": "bcb2f48fbc70cb48de1f218421c346a455b43a60a3ff04eacffb79d64b31c161",
    "InBothDirections.lean": "31d9bf390d8298e6af3f28676f549807c0cbd974bf6b504c53bab726d942bf47",
    "Interior.lean": "4dcd47f116fdc90cbc3b0fee3b1fcb390b235825d9254b1c508e9fbd6f142be8",
    "LimitsOfBlocks.lean": "686aafedf36a8e8e9e8b05a4e6b5158ca2be10b1b7c0def2d33797c466f45ed8",
    "LongIntervals.lean": "70b29bf48294edc0d39ad8c4118479514e08954492167033aeb8cfd97ee0b1ed",
    "NaturalTime.lean": "a9becbefd139d228e4b0ddc48f4d500bed950c4a54bd91c54b37149551ff825c"
}
for name, digest in expected.items():
    need(hashlib.sha256((shared/name).read_bytes()).hexdigest() == digest, name)
print('13 shared sources from The last intersection verified.', flush=True)

def isolate(folder,filename,changes,tmp):
    """Require a result on the original and an isolated type error per alteration."""
    import re
    lines = (folder/filename).read_text(encoding='utf-8').splitlines()
    (tmp/filename).write_text('\n'.join(lines)+'\n',encoding='utf-8')
    need(run(tmp,'lean',filename).strip()=='',filename)
    labels = []
    for idx,line in enumerate(lines):
        if '-- TEST ' not in line:
            continue
        label=line.split('-- TEST ')[1]
        old,new=changes[label]
        need(old!=new and line.count(old)==1 and label not in labels,label)
        # Each file differs from the type-checked original on exactly one line.
        trial=lines.copy()
        trial[idx]=line.replace(old,new)
        need(sum(i!=j for i,j in zip(trial,lines))==1,label)
        name='Test'+filename
        (tmp/name).write_text('\n'.join(trial)+'\n',encoding='utf-8')
        out=run(tmp,'lean',name,fail=True)
        matched=re.findall('^'+re.escape(name)+r':(\d+):\d+: error: (?:application )?type mismatch',out,re.M)
        last=next((i for i in range(idx+1,len(trial)) if not trial[i].strip()),len(trial))
        need(len(matched)==1 and out.count('error:')==1 and idx+1<=int(matched[0])<=last,(label,out))
        labels.append(label)
        print('   rejected',filename,label,'at',matched[0],flush=True)
    need(set(labels)==set(changes),labels)
    print(filename,len(labels),'accepted and',len(labels),'isolated changes rejected.',flush=True)

with tempfile.TemporaryDirectory(prefix='audit-sums-') as tmp:
    tmp = Path(tmp)
    def replay(names):
        out = run(tmp,'lean','--run',str(root/'Replay.lean'),*names).strip()
        print(out,flush=True)
        return out
    version=run(tmp,'lean','--version').strip()
    need('version 4.8.0,' in version,version)
    print(version,flush=True)
    done = []
    for folder,names,goal in groups:
        need(len(set(names))==len(names) and not set(done).intersection(names),names)
        need(set(names)=={p.stem for p in folder.glob('*.lean')},folder)
        total=sum(build(tmp,folder/(s+'.lean'),True) for s in names)
        done.extend(names)
        need(total==goal,(folder,total,goal))
        print(folder.name,total,'named theorems',flush=True)
        if len(done)==42:
            need('312 theorem constants checked' in replay(done),'base')
            tests=control(tmp,'Claims.lean')
            need(len(tests)==21 and tests==set(original['CHANGES']),tests)
        if len(done)==46:
            need('337 theorem constants checked' in replay(done),'grids')
    need(len(done)==53,'module count')
    result=replay(done)
    need('382 theorem constants checked' in result,'closure replay')
    isolate(root,'Claims.lean',original['CHANGES'],tmp)
    changes=json.loads((root/'changes.json').read_text())
    need(len(changes)==14 and len(original['CHANGES'])==21,'control count')
    isolate(root,'Additional.lean',changes,tmp)
    print('Clean checks completed.',flush=True)
