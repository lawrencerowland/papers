"""Build the mountain pass project and run trust and mutation checks."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "MountainPasses"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKED = """
passHeight_stable InteriorPass.circle_contact contact_critical circle_lemma
circle_gradient polar_slice polar_band Modulus.radius_spec Modulus.profile_bound
Modulus.osgood_tendsto density_ae exceptional_null area_probability
Regular.of_closed equation_two infinite_density fixed_law_null passMap_lipschitz
fixed_family uniform_no_pass
Modulus.primitive_lower Modulus.even_c1 Twin.c1 Twin.gradient_control
Twin.summit_values Twin.strict_peaks Twin.critical_iff Twin.boundary_neg
Twin.bridge Twin.pass_zero Twin.interior_pass Twin.axisChart Twin.saddle
Twin.vertical_width Twin.horizontal_width Twin.cover Twin.central_slice
Twin.outer_slice Twin.volume_inner Twin.volume_central Twin.volume_outer
Twin.band_volume Twin.equation_three lower_order Twin.sharp_order Twin.must_cross
section_four linearModulusExample
""".split()


def lean(source):
    return subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                          text=True, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)


def audit():
    for path in [ROOT / "Claim.lean", ROOT / "MountainPasses.lean", *SRC.glob("*.lean")]:
        if re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac)\b",
                     path.read_text()):
            raise SystemExit(f"Unreviewed proof mechanism in {path}")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    result = lean((ROOT / "Claim.lean").read_text() + "\n" +
                  "".join(f"#print axioms MountainPasses.{n}\n" for n in CHECKED))
    print(result.stdout, end="")
    result.check_returncode()
    if "warning:" in result.stdout:
        raise SystemExit("Review warnings in Claim.lean")
    for name in CHECKED:
        entry = re.search(r"'MountainPasses\." + re.escape(name) +
                          r"' depends on axioms:\s*\[([^]]+)\]", result.stdout)
        if not entry or set(x.strip() for x in entry[1].split(",")) != ALLOWED:
            raise SystemExit(f"Unexpected or missing axiom report for {name}")


def reject(module, old, new, diagnostic):
    source = (SRC / f"{module}.lean").read_text()
    if source.count(old) != 1:
        raise SystemExit(f"Negative control needs review in {module}")
    result = lean(source.replace(old, new))
    if (result.returncode != 1 or diagnostic not in result.stdout or
            "type mismatch" not in result.stdout.lower()):
        raise SystemExit(f"Unexpected result for {module} control\n{result.stdout}")
    print(f"Rejected {module} mutation as expected")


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
    print(f"Passed {len(CHECKED)} axiom checks and 6 negative controls.")
