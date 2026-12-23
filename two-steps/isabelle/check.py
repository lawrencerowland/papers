"""Replay the two steps proofs in Isabelle2025-2. Optional negative controls use disposable copies."""
import argparse
from collections import Counter
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
BRANCHES = {
    'Name_Test': ('ZF', 'name_test'),
    'Dense_Bridge': ('HOL', 'dense_bridge'),
    'Two_Steps': ('ZF', 'two_step_cover'),
    'Clique_Algebra': ('ZF', 'single_algebra'),
    'Clique_Review': ('ZF', 'review_clique_order'),
    'No_Injection': ('ZF', 'no_boolean_injection'),
}


def require(condition, why):
    if not condition:
        raise RuntimeError(why)


def source_check():
    counts = Counter()
    for session in ('HOL', 'ZF'):
        files = sorted((ROOT / session).glob('*.thy'))
        text = {p.stem: p.read_text(encoding='utf-8') for p in files}
        audits = [v for k, v in text.items() if k.endswith('_Audit')]
        results = Counter()
        definitions = Counter()
        for k, v in text.items():
            require('\r' not in v and v.endswith('\n'), f'Check newlines in {k}')
            require(not re.search(r'\b(?:oops|sorry|axiomatization)\b|^\s*axioms\b', v, re.I | re.M),
                    f'Unexpected proof shortcut in {k}')
            require(not re.search(r'^(?:ML|setup|method_setup)\b', v, re.M) or k.endswith('_Audit'),
                    f'Unexpected metaprogram in {k}')
            for t in re.findall(r'^(?:lemma|theorem) (\w+)', v, re.M):
                results[k + '.' + t] += 1
            for t in re.findall(r'^definition (\w+)', v, re.M):
                definitions[k + '.' + t + '_def_raw'] += 1
        named = Counter()
        expected = Counter()
        for a in audits:
            names = a.split('@{thms', 1)[1].split('}', 1)[0].strip().split()
            named.update(names)
            expected.update(re.findall(r'"([\w.]+_def_raw)"', a))
        require(named == results, f'{session} missing or extra proofs {results - named} {named - results}')
        require(expected == definitions,
                f'{session} mismatched definitions {definitions - expected} {expected - definitions}')
        require(max(named.values()) == 1 and max(expected.values()) == 1, 'Duplicate entries')
        counts[session] += len(results)
        print(f'{session}   {len(files)} theories, {len(results)} named results, {len(definitions)} definitions')
    print(f'{sum(counts.values())} named results listed once. This inventory alone checks no proofs.')


def replace_once(s, old, new):
    require(s.count(old) == 1, f'Expected exactly one occurrence of {old}')
    return s.replace(old, new)


def build(path, verbose=False, fail=None):
    args = ['isabelle', 'build', '-j', '1', '-o', 'threads=2', '-o', 'timeout=180', '-c', '-D', str(path)]
    run = subprocess.run(args, capture_output=True, text=True, errors='replace')
    out = run.stdout + run.stderr
    require('Consumer thread failure' not in out, f'Isabelle background task failed for {path.name}: {out[-1600:]}')
    ok = (run.returncode == 0) if fail is None else (run.returncode != 0 and re.search(fail, out))
    if fail is not None and 'Failed to' in fail:
        ok = ok and path.name == 'Check' and '/Check/' in out
    if not ok or verbose:
        print(out)
    require(ok, f'Unexpected result for {path.name}, expected {fail or "success"}')


def mutation(target, mode, verbose):
    session, theorem = BRANCHES[target]
    audit = f'Two_Steps_{session}_Audit'
    with TemporaryDirectory(prefix='two-steps-') as work:
        root = Path(work) / 'Check'
        shutil.copytree(ROOT / session, root)
        name = 'Step_Control_' + target + '_' + mode
        parent = 'HOL' if session == 'HOL' else 'ZF'
        deps = '  sessions "HOL-Library"\n' if session == 'HOL' else ''
        quick = 'true' if mode == 'gap' else 'false'
        (root / 'ROOT').write_text(
            f'session {name} = {parent} +\n  options [document = false, quick_and_dirty = {quick}]\n'
            f'{deps}  theories {audit}\n', encoding='utf-8')
        path = root / (target + '.thy')
        v = path.read_text(encoding='utf-8')
        if mode == 'gap':
            front, proof = v.split('theorem ' + theorem + ':', 1)
            if target == 'Clique_Review':
                statement, rest = proof.split('\n  unfolding P_def r_def', 1)
                require(rest.rstrip().endswith('\nend'), 'Last proof expected')
            else:
                statement, rest = proof.split('\nproof', 1)
                require(rest.rstrip().endswith('qed\n\nend'), 'Last proof expected')
            v = front + 'theorem ' + theorem + ':' + statement + '\nsorry\n\nend\n'
            error = r'A theorem has an unclosed hypothesis or uses a proof oracle'
        elif mode == 'extra':
            v = replace_once(v, '\nbegin\n', '\nbegin\n\naxiomatization where extra_hypothesis: "0=0"\n'
                             if session == 'ZF' else '\nbegin\n\naxiomatization where extra_hypothesis: "True"\n')
            error = r'Unexpected axioms beyond'
        else:
            # A materially different mathematical conclusion in each branch.
            old, new = {
                "Name_Test": [
                    'shows "has_table(P,r,b,F,W) \\<longleftrightarrow>',
                    'shows "\\<not>has_table(P,r,b,F,W) \\<longleftrightarrow>'
                ],
                "Dense_Bridge": [
                    '\"r\\<inter>E=p\\<inter>E\" \"F W H K r\"',
                    '\"r\\<inter>E=p\\<inter>E\" \"\\<not>F W H K r\"'
                ],
                "Two_Steps": [
                    'shows \"two_steps(positives(cliques(X,R)',
                    'shows \"\\<not>two_steps(positives(cliques(X,R)'
                ],
                "Clique_Algebra": [
                    "\\<and> \\<not>strong_ccc(C,incl_order(C)) \\<and>",
                    "\\<and> strong_ccc(C,incl_order(C)) \\<and>"
                ],
                "Clique_Review": [
                    "req_ccc(P,r) \\<and> \\<not>strong_ccc(P,r)",
                    "req_ccc(P,r) \\<and> strong_ccc(P,r)"
                ],
                "No_Injection": [
                    "shows \"\\<not>injects_into_clique(X,R,b,A)\"",
                    "shows \"injects_into_clique(X,R,b,A)\""
                ]
            }[target]
            v = replace_once(v, old, new)
            error = r'Failed to (apply|finish|refine)|Failed to show|Failed to match|OF: no unifiers'
        path.write_text(v, encoding='utf-8')
        build(root, verbose, error)
        print(f'{target} rejected {mode}', flush=True)


def main():
    flags = argparse.ArgumentParser(description=__doc__)
    flags.add_argument('--inventory', action='store_true', help='Only compare the sources to the audit indexes.')
    flags.add_argument('--controls', action='store_true', help=f'Also try {3 * len(BRANCHES)} alterations in temporary copies.')
    flags.add_argument('--verbose', action='store_true')
    opt = flags.parse_args()
    source_check()
    if opt.inventory:
        return
    require(shutil.which('isabelle'), 'Place Isabelle2025-2 on PATH to replay.')
    print(subprocess.check_output(['isabelle', 'version'],text=True).strip(),flush=True)
    build(ROOT, opt.verbose)
    print('Both sessions built from source.', flush=True)
    if opt.controls:
        for mode in ('gap', 'extra', 'reverse'):
            for target in BRANCHES:
                mutation(target, mode, opt.verbose)


if __name__ == '__main__':
    main()
