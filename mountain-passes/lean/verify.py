"""Build the mountain pass project and run trust and mutation checks."""
from pathlib import Path
from collections import defaultdict
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "MountainPasses"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLAIM = ROOT / "Claim.lean"
REQUIRED = """
infinite_density fixed_law_null fixed_family uniform_no_pass Twin.sharp_order
section_four linearModulusExample Ridge.Sector.saddle_density Ridge.Sector.S_modulus
Ridge.Normalized.flatten Ridge.Relocation.finite_sites Ridge.Recipe.weighted
Ridge.Assembly.equation_one Ridge.Assembly.varies Ridge.in_order Ridge.Tree.Named.lowest
Ridge.Tree.prescribe Ridge.Example.waterline Ridge.Example.swapped
""".split()


def lean(source):
    return subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                          text=True, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)


def declarations(path):
    """Read the simple namespace and declaration layout used in this project."""
    text = path.read_text(encoding="utf-8")
    if re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b", text):
        raise SystemExit(f"Unreviewed proof mechanism in {path}")
    ns = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end "):
            if ns.pop() != line.split()[1]:
                raise SystemExit(f"Review namespace in {path}")
        m = re.match(r"^(?:@\[.+?\] )?(private )?(theorem|lemma|def|abbrev|instance|"
                     r"structure|inductive) ([\w'.]+)", line)
        if m:
            yield bool(m[1]), m[2], ".".join([*ns, m[3]])
    if ns:
        raise SystemExit(f"Unclosed namespace in {path}")


def inspect(path, names):
    # Private constants must be queried in their defining file.
    source = path.read_text(encoding="utf-8")
    result = lean(source + "\n" + "".join(f"#print axioms {n}\n" for n in names))
    if result.returncode or "warning:" in result.stdout:
        print(result.stdout)
        raise SystemExit(f"Check Lean diagnostics for {path}")
    for name in names:
        key = r"'(?:_private\._stdin\.\d+\.)?" + re.escape(name) + "'"
        entry = re.search(key + r" depends on axioms:\s*\[([^]]+)\]", result.stdout)
        if not entry:
            if re.search(key + r" does not depend on any axioms", result.stdout):
                continue
            raise SystemExit(f"Missing axiom report for {name}")
        axioms = {x.strip() for x in entry[1].split(",")}
        if not axioms <= ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {axioms - ALLOWED}")
        if name.removeprefix("MountainPasses.") in REQUIRED:
            print(entry[0], flush=True)


def audit():
    groups = defaultdict(list)
    kinds = {}
    for path in [CLAIM, ROOT / "MountainPasses.lean", *sorted(SRC.rglob("*.lean"))]:
        for private, kind, name in declarations(path):
            if name in kinds:
                raise SystemExit(f"Duplicate name {name}")
            kinds[name] = kind
            groups[path if private else CLAIM].append(name)
    counts = len(kinds), sum(k == "theorem" for k in kinds.values())
    if counts != (1343, 1058) or any("MountainPasses." + n not in kinds for n in REQUIRED):
        raise SystemExit(f"Review declaration coverage: {counts}")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    for path, names in groups.items():
        inspect(path, names)
    print(f"Passed {counts[0]} axiom checks including {counts[1]} named theorems.", flush=True)


def reject(module, old, new, diagnostic):
    path = CLAIM if module == "Claim" else SRC / f"{module}.lean"
    source = path.read_text(encoding="utf-8")
    if source.count(old) != 1:
        raise SystemExit(f"Negative control needs review in {module}: {old}")
    result = lean(source.replace(old, new))
    if (result.returncode != 1 or diagnostic not in result.stdout or
            "type mismatch" not in result.stdout.lower()):
        print(result.stdout)
        raise SystemExit(f"Unexpected result for {module} control")
    print(f"Rejected {module} mutation at {diagnostic}", flush=True)


if __name__ == "__main__":
    audit()
    reject("Pass", "sSup (minima f P Q)", "sInf (minima f P Q)", "le_csSup")
    reject("Polar", "ENNReal.ofReal (2 * ε) * (∫⁻ r in Ioo 0 R,",
           "ENNReal.ofReal (4 * ε) * (∫⁻ r in Ioo 0 R,", "polar_slice")
    reject("Law", "(hdiv : osgood ω = ⊤)", "(hdiv : osgood ω ≠ ⊤)", "osgood_tendsto")
    reject("Saddle", "(e z).val.re ^ 2 - (e z).val.im ^ 2",
           "(e z).val.re ^ 2 + (e z).val.im ^ 2", "congrArg₂")
    reject("Sharpness", "(136 / π) * (1 + cutoff ω ε)",
           "(13 / π) * (1 + cutoff ω ε)", "Twin.equation_three")
    reject("Sharpness", "(∀ z ∈ disc, ∇ f z = 0 ↔ z = 0 ∨ z = P ∨ z = Q)",
           "(∀ z ∈ disc, ∇ f z = 0 ↔ z = P ∨ z = Q)", "Twin.critical_iff")
    reject("Ridge/Saddle/LocalDensity", "ENNReal.ofReal (coeff f R) • volume.restrict",
           "ENNReal.ofReal (2*coeff f R) • volume.restrict", "constant_law")
    reject("Ridge/Area/Ordinary", ": Motion U w ordinary :=",
           ": Motion U ordinary w :=", "fromBox")
    reject("Ridge/Prescribe", "T.LCA a c v ∧ t ≤ p v", "T.LCA a c v ∧ t < p v", "reads hn H")
    reject("Claim", "T.Solution w q site u (F q)", "T.Solution w q site u (F p)", "h q")
    reject("Claim", "if site (.inl i) ∈ C", "if site (.inl i) ∈ disc", "H.distribution")
    reject("Ridge/Waterline", "island g false = island g true",
           "island g false ≠ island g true", "one hg")
    reject("Ridge/Waterline", "PairAt (2/3) (2/5) g", "PairAt (1/3) (2/5) g", "hg")
    print("Passed 13 negative controls.")
