"""Rebuild the formal article, with two pinned external checkouts and no publishing."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
NOTE = ROOT.parent / "terrain" / "lean"
PAPERS = "6aeb2476869abf64424bec73fd1bc0f1e735bf15"
FIXED = "770940ddf9878cf61952ed53d910b92bca841838"
MODS = "Core Interior Densities Averages Pulse Rows Decay Detector Readout Risk Limits".split()
PORT = ["cubical_sperner_prep","cubical_sperner","apply_cubical_sperner","convex_homeos","brouwer"]
EDITS = {
  "cubical_sperner_prep": [
    [
      "import Mathlib.Tactic\n",
      "import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.NthRewrite\nimport Mathlib.Tactic.Contrapose\nimport Mathlib.Tactic.Tauto\nimport Mathlib.Tactic.Positivity\nimport Mathlib.Tactic.Push\nimport Mathlib.Tactic.Cases\n"
    ],
    [
      "push Not at",
      "push_neg at"
    ],
    [
      "not_lt_zero,",
      "not_lt_zero',"
    ]
  ],
  "cubical_sperner": [
    [
      "Function.Surjective.injective_of_finite",
      "Function.Surjective.injective_of_fintype"
    ],
    [
      "exact Finset.mem_coe.mpr (Finset.mem_filter.mpr\n        ⟨Finset.mem_univ I, (hcomp I).mp (h4 ▸ h3)⟩)",
      "exact (hcomp I).mp (h4 ▸ h3)"
    ]
  ],
  "apply_cubical_sperner": [
    [
      "@tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _",
      "tendsto_one_div_add_atTop_nhds_zero_nat"
    ]
  ]
}
EXPECTED = {
  "cubical_sperner_prep": "1ec166d9156debd599bf785f58afcb3ed0dd627f72d22298a9ecca7910ba8e0e",
  "cubical_sperner": "691142d5235f205f4b0d2b27237e73e10989112eea5b8fab190eeffc7570d72a",
  "apply_cubical_sperner": "457dcf70cb4eef21758aa1682a0372b1cbb2cf2016660723fbd153a57544b02e",
  "convex_homeos": "c9ee9d5b6ce22a8d84d1b391f7a77de2e12a5a13c5cb12f723b61e287436269a",
  "brouwer": "b014d761a559abbb87eebe4299191571c85de37f2d967ef0ee16e1ec2148d7de"
}
CONTROLS = [
  [
    "drop the relative interior",
    "A y ∈ intrinsicInterior ℝ (A '' P)) ∧",
    "A y ∈ (A '' P)) ∧"
  ],
  [
    "shift every exact average",
    "∫ x, φ k x * q x ∂μ :=",
    "(∫ x, φ k x * q x ∂μ) + 1 :="
  ],
  [
    "ask for negative distance",
    "dist (G i p) q < e",
    "dist (G i p) q < -e"
  ],
  [
    "replace the closed rows by open rows",
    "IsClosed (F n j)",
    "IsOpen (F n j)"
  ],
  [
    "reverse the heat exponent",
    "Real.exp (-(k:ℝ)^2) * u k = background",
    "Real.exp ((k:ℝ)^2) * u k = background"
  ],
  [
    "discard frequency growth",
    "2^(m+4) < N m",
    "N m < 2^(m+4)"
  ],
  [
    "replace the cap by a floor",
    " p‖ ≤ H)",
    " p‖ ≥ H)"
  ],
  [
    "retain the forbidden minimum",
    "E \\ {sInf E}",
    "E \\ ∅"
  ],
  [
    "reduce the exact radius",
    "425 25",
    "425 24"
  ],
  [
    "reduce the finite radius",
    "400 400",
    "400 399"
  ],
  [
    "demand a perfect fit from finite support",
    "A z = A y ∧ dist z y < ε",
    "A z = A y ∧ z = y"
  ],
  [
    "allow a separate bound for each approximate source",
    "(∀ i k, |u i k| * (k:ℝ)^d ≤ J)",
    "(∀ i k, |u i k| * (k:ℝ)^d ≤ J + (i:ℝ))"
  ]
]

def check(ok, detail):
    if not ok:
        raise SystemExit(detail)

def capture(cwd, *args):
    return sp.check_output(args, cwd=cwd, text=True).strip()

def port(repo, name):
    path = "FixedPointTheorems/" + name + ".lean"
    source = sp.check_output(["git", "show", FIXED + ":" + path], cwd=repo, text=True)
    for before, after in EDITS.get(name, []):
        check(before in source, "Port mismatch in " + path)
        source = source.replace(before, after)
    check(hashlib.sha256(source.encode()).hexdigest() == EXPECTED[name],
          "Unexpected ported content in " + path)
    return source

def sources(fixed):
    entries = {}
    for m in PORT:
        entries["FixedPointTheorems/" + m] = port(fixed, m)
    # Only read the predecessor's module order. Do not import its runner.
    order = re.search(r"^MODULES = (.+)$", (NOTE / "verify.py").read_text(), re.M)
    prev = json.loads(order[1])
    check(len(prev) == 43 and prev[-1] == "Combined", "Review predecessor")
    for m in prev:
        entries["Missing/" + m] = (NOTE / "Missing" / (m + ".lean")).read_text()
    for m in MODS:
        entries["Distribution/" + m] = (ROOT / "Distribution" / (m + ".lean")).read_text()
    entries["Claim"] = (ROOT / "Claim.lean").read_text()
    bad = r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|implemented_by|partial|opaque|extern)\b"
    for name, text in entries.items():
        check(not re.search(bad, text), "Review proof mechanism in " + name)
    return entries

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("papers", type=Path)
    ap.add_argument("fixed", type=Path)
    args = ap.parse_args()
    papers, fixed = args.papers.resolve(), args.fixed.resolve()
    check(capture(papers, "git", "rev-parse", "HEAD") == PAPERS, "Review the Papers commit")
    check(not capture(papers, "git", "status", "--porcelain", "--", "two-summits/lean",
                      "mountain-passes/lean"), "Use a clean earlier proof checkout")
    lake = papers / "two-summits/lean"
    check((lake / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.24.0", "Toolchain")
    entries = sources(fixed)
    imports = {m for src in entries.values() for m in
               re.findall(r"^import (Mathlib\.[\w.]+)", src, re.M)}
    sp.run(["lake", "build", "Paired.Conventions", "Paired.Climb", *sorted(imports)],
           cwd=lake, check=True)
    lean = capture(lake, "lake", "env", "which", "lean")
    check("version 4.24.0" in capture(lake, lean, "--version"), "Unexpected compiler")
    lp = capture(lake, "lake", "env", "printenv", "LEAN_PATH")
    paths = [str((lake / d).resolve()) for d in lp.split(os.pathsep) if d]
    with TemporaryDirectory(prefix="exact-laws-") as tmp:
        cwd = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]))

        def run(*args, source=None, ok=True):
            proc = sp.run([lean, "-DwarningAsError=true", *args], cwd=cwd, env=env,
                          text=True, input=source, stdout=sp.PIPE, stderr=sp.STDOUT)
            if ok:
                check(proc.returncode == 0, proc.stdout)
            return proc

        for path, src in entries.items():
            file = cwd / (path + ".lean")
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(src)
            run("-o", path + ".olean", path + ".lean")
            print("Checked", path, flush=True)
        names = ["brouwer_fixed_point"]
        for mod in MODS:
            src = entries["Distribution/" + mod]
            check(src.count("namespace Distribution\n") == 1, "Check namespace in " + mod)
            decls = re.findall(r"^(?:theorem|lemma|def|structure|abbrev|inductive|instance) ([\w'.]+)",
                               src, re.M)
            names += ["Distribution." + d for d in decls]
        check(len(names) == len(set(names)) == 51, "Review public declaration count")
        audit = run("--stdin", source="import Claim\n" + "".join(
            "#print axioms " + n + "\n" for n in names)).stdout
        print(audit, flush=True)
        for name in names:
            if "'" + name + "' does not depend on any axioms" in audit:
                continue
            m = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]", audit)
            check(m and set(map(str.strip, m[1].split(","))) <=
                  {"propext", "Classical.choice", "Quot.sound"}, "Axiom check failed for " + name)

        for label, before, after in CONTROLS:
            src = entries["Claim"]
            check(src.count(before) == 1 and before != after, "Review control " + label)
            proc = run("--stdin", source=src.replace(before, after), ok=False)
            log = proc.stdout.lower()
            check(proc.returncode == 1 and "type mismatch" in log and not any(x in log for x in
                  ("unknown module", "unknown identifier", "unexpected token", "unknown constant",
                   "heartbeat", "timeout", "invalid field", "out of memory")),
                  "Control failed: " + label + "\n" + proc.stdout[:750])
            print("Rejected", label, flush=True)
        print("Audited", len(names)-1, "article declarations and Brouwer. Rejected",
              len(CONTROLS), "negative controls.")

if __name__ == "__main__":
    main()
