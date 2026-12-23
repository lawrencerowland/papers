"""Optional derivability check against the entire original K18 file.
Run with Lean 4.33.1, Python 3.9+ and the archive from Zenodo 23795768.
No downloads. All compilation takes place inside a new temporary folder.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import os
import subprocess
import sys


def require(ok, message):
    if not ok:
        sys.exit(message)


def check(folder, name):
    print('Checking ' + name, flush=True)
    result = subprocess.run(
        ['lean', '--trust=0', name + '.lean', '-o', name + '.olean'],
        text=True, cwd=folder, env=dict(os.environ, LEAN_PATH=str(folder)),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout
    if result.returncode or 'sorryAx' in out or 'PANIC' in out or 'error:' in out:
        print(out)
        sys.exit('Check failed for ' + name)
    for line in out.splitlines():
        if 'warning:' in line or 'depends on axioms:' in line:
            print(line)
    if name == 'NoProof':
        for th in ['not_derivable', 'no_collapse_derivation', 'derivable_with_two', 'two_members']:
            require("'External." + th + "' depends on axioms:" in out, 'Missing audit of ' + th)


def main():
    require(len(sys.argv) == 2, 'Usage: python3 full/check.py /path/to/ontological-lgeneral-semantics.zip')
    src = Path(__file__).resolve().parents[1]
    archive = Path(sys.argv[1])
    require(sha256(archive.read_bytes()).hexdigest() ==
            '612ebb1341278f8434baf80a174a6eff57524033b54f31f506597c1a4cbd744e',
            'Expected the original ZIP from Zenodo 23795768')
    version = subprocess.check_output(['lean', '--version'], text=True)
    print(version.strip())
    require('version 4.33.1,' in version, 'This second run uses Lean 4.33.1')
    with TemporaryDirectory(prefix='formal-philosophy-') as directory:
        job = Path(directory)
        with ZipFile(archive) as z:
            k18 = z.read('checks/K18-FMAll.lean')
        require(sha256(k18).hexdigest() ==
                'a8ca6f9e62d268a8ef80deb8f1ce9bc8ceb86acfb7762929308fd7e27d7c8c3d',
                'Unexpected K18 source')
        (job/'K18.lean').write_bytes(k18)
        # Only the elementary stream results are needed. Omit the unrelated
        # import and the application to the separate restricted-predicate API.
        cylinder = (src/'Cylinders.lean').read_text(encoding='utf-8')
        require(cylinder.startswith('import Essence\n'), 'Unexpected Cylinders header')
        marker = '#print axioms Cylinders.nePositive\n'
        require(cylinder.count(marker) == 1, 'Unexpected Cylinders ending')
        core = cylinder.split('\n', 1)[1].partition(marker)[0] + marker
        (job/'Cylinders.lean').write_text(core, encoding='utf-8')
        shared = ['Symmetries', 'Spaces', 'Language', 'Syntax', 'Binary']
        for name in shared:
            (job/(name+'.lean')).write_bytes((src/(name+'.lean')).read_bytes())
        bridge = (src/'CheckL.lean').read_text(encoding='utf-8')
        require(bridge.startswith('import Interface\n'), 'Unexpected CheckL header')
        (job/'CheckL.lean').write_text(bridge.replace('import Interface\n', 'import K18\n', 1), encoding='utf-8')
        (job/'NoProof.lean').write_bytes((src/'full/NoProof.lean').read_bytes())
        for name in ['K18', 'Cylinders', *shared, 'CheckL', 'NoProof']:
            check(job, name)
        print('Full derivability check passed.')


if __name__ == '__main__':
    main()
