"""Run the integer checks, rebuild the proof and test the statement.

Only the standard library is needed on the Python side.
Use Lean and Mathlib 4.8.0. See README.md for the environment.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
EXTRA = [str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def lean(d, *args, negative=False):
    path = os.pathsep.join([str(d), *EXTRA])
    p = subprocess.run(["lean", "-j2", *args], cwd=d, env=dict(os.environ, LEAN_PATH=path),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    require(p.returncode == int(negative), (args, p.returncode, p.stdout))
    return p.stdout


def controls(d):
    texts = (ROOT / "Claim.lean").read_text(encoding="utf-8").split("\n\n")
    lines = ["import Answer", "open CoinQuestion Eighteen.Line MeasureTheory", ""]
    tests = []
    for block in texts:
        if not block.startswith("theorem "):
            continue
        content = block.splitlines()
        for i, line in enumerate(content):
            if "-- TEST " not in line:
                continue
            start, rule = line.split("-- TEST ")
            old, new = rule.strip().split(" => ", 1)
            require(start.count(old) == 1, line)
            copy = [s.split("-- TEST ")[0] for s in content]
            copy[i] = start.replace(old, new)
            copy[0] = re.sub(r"^theorem \w+ ", "example ", copy[0])
            tests.append((len(lines) + 1, len(lines) + len(copy)))
            lines.extend(copy + [""])
    (d / "Changed.lean").write_text("\n".join(lines), encoding="utf-8")
    bad = lean(d, "Changed.lean", negative=True)
    errors = [int(n) for n in re.findall(
        r"^Changed.lean:(\d+):\d+: error: (?:application )?type mismatch", bad, re.M)]
    require(len(errors) == bad.count("error:") == len(tests) == 8 and
            all(a <= z <= b for (a, b), z in zip(tests, errors)), bad)
    print(len(tests), "altered statements rejected by type mismatch.", flush=True)


def names(p):
    ns = []
    for line in p.read_text(encoding="utf-8").splitlines():
        line = line.removeprefix("@[simp] ")
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        if line.startswith("end "):
            require(ns.pop() == line.split()[1], line)
        if line.startswith("theorem "):
            yield ".".join(ns + [line.split()[1]])
    require(not ns, p.name)


def audit(d, order):
    wanted = [n for k in order for n in names(d / (k + ".lean"))]
    require(len(wanted) == len(set(wanted)) and "Eighteen.Line.answer" in wanted
            and "Review.complete" in wanted, "Missing or duplicate audit names")
    script = "import Claim\n" + "".join("#print axioms " + n + "\n" for n in wanted)
    (d / "Audit.lean").write_text(script, encoding="utf-8")
    found = []
    for line in lean(d, "Audit.lean").splitlines():
        m = re.fullmatch(r"'([^\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(m, line)
        axioms = set(m.group(2).split(", ")) if m.group(2) else set()
        require(axioms <= ALLOWED, line)
        found.append(m.group(1))
        if m.group(1) in {"Eighteen.Line.answer", "Review.complete"}:
            print(line, flush=True)
    require(found == wanted, "Incomplete audit")
    print(len(found), "named theorems audited. Only propext, Classical.choice and Quot.sound allowed.",
          flush=True)


def prepare(d):
    print("Original integer checks (external to Lean)", flush=True)
    for name in ["causal18.py", "uppercausal18.py"]:
        subprocess.run([sys.executable, "-I", str(ROOT / "original" / name)], cwd=d, check=True)
    print("Recompute witnesses and emit Lean data modules", flush=True)
    shutil.copytree(ROOT / "original", d / "original")
    (d / "src").mkdir()
    for p in (ROOT / "src").glob("*.lean"):
        if not re.fullmatch(r"Costs\d+|Stakes|Checked17|Checked18|Machine", p.stem):
            shutil.copyfile(p, d / "src" / p.name)
    shutil.copyfile(ROOT / "Claim.lean", d / "src" / "Claim.lean")
    for name in ["witness.py", "prepare.py"]:
        shutil.copyfile(ROOT / name, d / name)
    subprocess.run([sys.executable, "-I", "-c",
                    "import runpy,sys; sys.path.insert(0, '.'); runpy.run_path('prepare.py')"],
                   cwd=d, check=True)


def compile_all(d):
    deps = {}
    for p in sorted((d / "src").glob("*.lean")):
        s = p.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/|--[^\n]*", "", s, flags=re.S)
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial)\b", stripped), p)
        imports = re.findall(r"^import ([A-Za-z0-9._]+)", s, re.M)
        deps[p.stem] = {k for k in imports if not k.startswith("Mathlib.")}
        shutil.copyfile(p, d / p.name)
    require(set(deps).difference(*deps.values()) == {"Claim"}, "Unexpected top module")

    def build(name):
        out = lean(d, "-o", name + ".olean", name + ".lean")
        require(not out.strip(), (name, out))
        return name

    order = []
    with ThreadPoolExecutor(int(os.environ.get("PROOF_JOBS", "2"))) as pool:
        while len(order) < len(deps):
            ready = sorted(n for n in deps if n not in order and deps[n].issubset(order))
            require(ready, "Unresolved import or cycle")
            order.extend(pool.map(build, ready))
    print(len(order), "modules rebuilt, including Claim.lean.", flush=True)
    return order


def main():
    with tempfile.TemporaryDirectory(prefix="eighteen-") as tmp:
        d = Path(tmp)
        version = lean(d, "--version").strip()
        print(version, flush=True)
        require("version 4.8.0," in version, "Use Lean 4.8.0 with Mathlib v4.8.0")
        prepare(d)
        order = compile_all(d)
        audit(d, order)
        print(lean(d, "--run", str(ROOT / "Replay.lean"), *order).strip(), flush=True)
        controls(d)
        print("All checks passed.")


if __name__ == "__main__":
    main()
