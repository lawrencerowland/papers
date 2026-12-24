"""Replay the skyline project and check proof dependencies and mutations."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "MountainPasses"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKED = """
Skyline.Camera.image
Skyline.Camera.on_ray
Skyline.Camera.imageGrade
Skyline.Camera.viewGrade
Skyline.Camera.chord
Skyline.Camera.chord_angles
Skyline.Camera.run
Skyline.Camera.run_sq
Skyline.Camera.run_pos
Skyline.Camera.perspective_grade
Skyline.Camera.same_range
Skyline.Camera.correction
Skyline.Observation.interval
Skyline.Observation.strip
Skyline.Observation.smooth
Skyline.Observation.parallel
Skyline.Observation.no_higher
Skyline.Observation.same_outline
Skyline.Observation.crossing
Skyline.Observation.floors
Skyline.Observation.highest_floor
Skyline.Observation.scaled
Skyline.Observation.fan
Skyline.Observation.fan_angle
Skyline.Observation.fan_midpoint
Skyline.Camera.level_chord
Skyline.Ridge.band
Skyline.Ridge.n
Skyline.Ridge.m
Skyline.Ridge.f
Skyline.Ridge.mix
Skyline.Ridge.weights
Skyline.Ridge.mix_near
Skyline.Ridge.mix_middle
Skyline.Ridge.mix_far
Skyline.Ridge.mix_le
Skyline.Ridge.mix_max
Skyline.Ridge.t₁
Skyline.Ridge.t₂
Skyline.Ridge.ramp
Skyline.Ridge.profile
Skyline.Ridge.nearLine
Skyline.Ridge.midLine
Skyline.Ridge.farLine
Skyline.Ridge.ground
Skyline.Ridge.sky
Skyline.Ridge.smooth₁
Skyline.Ridge.smooth₂
Skyline.Ridge.profile_smooth
Skyline.Ridge.ground_smooth
Skyline.Ridge.skyline
Skyline.Ridge.majorants
Skyline.Ridge.ground_le
Skyline.Ridge.timeA
Skyline.Ridge.timeB
Skyline.Ridge.timeC
Skyline.Ridge.onA
Skyline.Ridge.onB
Skyline.Ridge.onC
Skyline.Ridge.skyA
Skyline.Ridge.skyB
Skyline.Ridge.skyC
Skyline.Ridge.riseA
Skyline.Ridge.riseB
Skyline.Ridge.riseC
Skyline.Ridge.sky_rises
Skyline.Ridge.parallel
Skyline.Ridge.rise_table
Skyline.Ridge.AtMostOne
Skyline.Ridge.forces_weight
Skyline.Ridge.one_pitch
Skyline.Ridge.infill_reversal
Skyline.Ridge.thirty_degrees
Skyline.Ridge.switching
Skyline.Ridge.switching_smooth
Skyline.Ridge.switching_inside
Skyline.Ridge.walk
Skyline.Ridge.switching_on
Skyline.Ridge.switching_all
Skyline.Terrain
Skyline.outline
Skyline.fill
Skyline.grade
Skyline.angle
Skyline.top
Skyline.projection
Skyline.fill_nonneg
Skyline.secant_bounds
Skyline.finite_fill
Skyline.active_derivative
Skyline.cross
Skyline.depth
Skyline.speed
Skyline.walkGrade
Skyline.speed_pos
Skyline.route_derivative
Skyline.differential_fill
Skyline.weak_minimax
Skyline.raySlope
Skyline.perspective
Skyline.bearing
Skyline.pass_obstruction
Skyline.Ridge.hollow
Skyline.Ridge.terrain
Skyline.Ridge.strip
Skyline.Ridge.hollow_zero
Skyline.Ridge.hollow_one
Skyline.Ridge.hollow_barrier
Skyline.Ridge.hollow_positive
Skyline.Ridge.n_bound
Skyline.Ridge.hollow_le
Skyline.Ridge.terrain_smooth
Skyline.Ridge.same_grade
Skyline.Ridge.same_outline
Skyline.Ridge.forced
Skyline.Ridge.straight
Skyline.Ridge.first_turn
Skyline.Ridge.second_turn
Skyline.Ridge.in_strip
Skyline.Ridge.attainable
Skyline.Ridge.exact_gap
Skyline.Ridge.same_view_different_cost
Skyline.Ridge.near_weight
Skyline.Ridge.far_weight
Skyline.Ridge.mix_ge
Skyline.Ridge.A_start
Skyline.Ridge.A_end
Skyline.Ridge.B_end
Skyline.Ridge.C_start
Skyline.Ridge.C_end
Skyline.Ridge.A_bounds
Skyline.Ridge.C_bounds
Skyline.Ridge.lateral_travel
Skyline.Ridge.gain_of_angle
Skyline.Ridge.lateral_angle
Skyline.Ridge.far_gap
Skyline.Ridge.broken_line
Skyline.Ridge.first_active
Skyline.Ridge.middle_dominates
Skyline.Ridge.second_active
Skyline.Ridge.near_gap
Skyline.Ridge.depth_barrier
Skyline.Ridge.gap_left
Skyline.Ridge.gap_right
Skyline.Ridge.unavoidable_gap
""".split()


def lean(source):
    return subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                          text=True, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)


def declarations():
    """Index all named top-level declarations in these six source files."""
    for path in sorted(SRC.glob("*.lean")):
        namespace = []
        for line in path.read_text().splitlines():
            if line.startswith("namespace "):
                namespace.append(line.split()[1])
            elif line.startswith("end "):
                if namespace.pop() != line.split()[1]:
                    raise SystemExit(f"Unbalanced namespace in {path}")
            match = re.match(r"^(?:@\[.*?\]\s*)?(?:theorem|lemma|def|abbrev) ([^\s:(]+)", line)
            if match:
                yield ".".join(namespace + [match[1]]).removeprefix("MountainPasses.")


def audit():
    if list(declarations()) != CHECKED:
        raise SystemExit("Declaration inventory changed. Review before updating the audit.")
    for path in [ROOT / "Claim.lean", ROOT / "MountainPasses.lean", *SRC.glob("*.lean")]:
        if re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac)\b",
                     path.read_text()):
            raise SystemExit(f"Unreviewed proof mechanism in {path}")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Claim.lean"], cwd=ROOT, check=True)
    result = lean("import MountainPasses\n" +
                  "".join(f"#print axioms MountainPasses.{n}\n" for n in CHECKED))
    print(result.stdout, end="")
    result.check_returncode()
    for name in CHECKED:
        entry = re.search(r"'MountainPasses\." + re.escape(name) +
                          r"' depends on axioms:\s*\[([^]]+)\]", result.stdout)
        if not entry or set(x.strip() for x in entry[1].split(",")) != ALLOWED:
            raise SystemExit(f"Unexpected or missing axiom report for {name}")


def reject(module, old, new, diagnostic, kind="type mismatch"):
    source = (SRC / f"{module}.lean").read_text()
    if source.count(old) != 1:
        raise SystemExit(f"Negative control needs review in {module}")
    result = lean(source.replace(old, new))
    if (result.returncode != 1 or diagnostic not in result.stdout or
            kind not in result.stdout.lower()):
        raise SystemExit(f"Unexpected result for {module} control\n{result.stdout}")
    print(f"Rejected {module} mutation as expected")


if __name__ == "__main__":
    audit()
    reject("Skyline", "speed v * Real.tan (angle (walkGrade A v)) + deriv",
           "speed v * Real.tan (angle (walkGrade A v)) - deriv", "cross A * 2", "unsolved goals")
    reject("Traverse", "1 < Y 805 - Y 230 :=\n  (lateral_travel",
           "2 < Y 805 - Y 230 :=\n  (lateral_travel", "lateral_travel")
    reject("SkylinePass", "↔ 100/27 + d ≤ L) :=",
           "↔ 100/27 - d ≤ L) :=", "exact_gap hd")
    reject("Ridge", "riseA (walk switching) = 58 ∧",
           "riseA (walk switching) = 57 ∧", "sky_rises")
    reject("Camera", " - k*(s-r)/(2*sin δ) :=",
           " + k*(s-r)/(2*sin δ) :=", "k * s * r", "unsolved goals")
    reject("Observation", "IsGreatest (floors c d a b) (c - d)",
           "IsGreatest (floors c d a b) (c + d)", "linarith", "failed")
    reject("Observation", "(4*k*Real.sin δ) = -k :=",
           "(4*k*Real.sin δ) = k :=", "⊢ -(k * 4) = k * 4", "unsolved goals")
    print(f"Passed {len(CHECKED)} axiom checks and 7 negative controls.")
