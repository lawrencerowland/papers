import Paired.Layout
/-! The complete row profile, written as a sum of globally smooth ramps.
The interval formulae include both endpoints, even for a collapsed ramp. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace Paired.Layout
variable {S : Set ℝ} (B : Layout S) (s : S)

def R (y : ℝ) :=
  800*ramp (-2) (-1) y + (B.M-800)*ramp (-1) B.a y +
    (B.high s (B.L+B.a-y)-B.M) + (B.high s (B.t s+y-B.b s)-s.val) +
    (Slide.summit B.M (B.t s) y-B.M) + (B.high s (B.L+B.r s-y)-B.M) +
    (B.lowPart s ((B.d-y)/3)-s.val) - B.m*ramp B.d 2 y

theorem R_smooth : ContDiff ℝ ∞ (B.R s) := by
  have hh := Slide.smooth B.M (B.good s)
  unfold R
  fun_prop

theorem cuts :
    -1 < B.a ∧ B.a ≤ B.b s ∧ B.b s ≤ B.l s ∧ B.l s < B.r s ∧
    B.r s ≤ B.e s ∧ B.e s ≤ B.d ∧ B.d < 2 ∧ B.l s = B.b s+B.L-B.t s ∧
    B.e s = B.r s+B.L-B.t s ∧ B.b s = B.a+B.L-B.t s ∧ B.e s = B.d-3*B.t s :=
  ⟨B.start,B.ab s,B.bl s,B.lr s,B.re s,B.ed s,B.last,B.left_length s,B.rear_length s,rfl,rfl⟩

theorem part_near :
    EqOn (segment (-2) (-1) 0 800) (B.R s) (Icc (-2) (-1)) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R segment
  rw [before B.start (y := y) (by linarith),
    B.high_end s (y := B.L+B.a-y) (by linarith),
    B.high_at s (y := B.t s+y-B.b s) (by linarith),
    Slide.before B.M (B.good s) (show y ≤ B.l s by linarith),
    B.high_end s (y := B.L+B.r s-y) (by linarith),
    B.low_at s (y := (B.d-y)/3) (by linarith),
    before B.last (y := y) (by linarith)]
  ring

theorem part_slope :
    EqOn (segment (-1) B.a 800 B.M) (B.R s) (Icc (-1) B.a) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R segment
  rw [after (by norm_num : (-2:ℝ) < -1) (y := y) (by linarith),
    B.high_end s (y := B.L+B.a-y) (by linarith),
    B.high_at s (y := B.t s+y-B.b s) (by linarith),
    Slide.before B.M (B.good s) (show y ≤ B.l s by linarith),
    B.high_end s (y := B.L+B.r s-y) (by linarith),
    B.low_at s (y := (B.d-y)/3) (by linarith),
    before B.last (y := y) (by linarith)]
  ring

theorem part_down :
    EqOn (fun y => B.H (B.L+B.a-y)) (B.R s) (Icc B.a (B.b s)) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R
  rw [after (by norm_num : (-2:ℝ) < -1) (y := y) (by linarith),
    after B.start (y := y) (by linarith),
    B.high_in s (y := B.L+B.a-y) (by linarith),
    B.high_at s (y := B.t s+y-B.b s) (by linarith),
    Slide.before B.M (B.good s) (show y ≤ B.l s by linarith),
    B.high_end s (y := B.L+B.r s-y) (by linarith),
    B.low_at s (y := (B.d-y)/3) (by linarith),
    before B.last (y := y) (by linarith)]
  ring

theorem part_up :
    EqOn (fun y => B.H (B.t s+y-B.b s)) (B.R s) (Icc (B.b s) (B.l s)) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R
  rw [after (by norm_num : (-2:ℝ) < -1) (y := y) (by linarith),
    after B.start (y := y) (by linarith),
    B.high_at s (y := B.L+B.a-y) (by linarith),
    B.high_in s (y := B.t s+y-B.b s) (by linarith),
    Slide.before B.M (B.good s) (show y ≤ B.l s by linarith),
    B.high_end s (y := B.L+B.r s-y) (by linarith),
    B.low_at s (y := (B.d-y)/3) (by linarith),
    before B.last (y := y) (by linarith)]
  ring

theorem part_far :
    EqOn (Slide.summit B.M (B.t s)) (B.R s) (Icc (B.l s) (B.r s)) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R
  rw [after (by norm_num : (-2:ℝ) < -1) (y := y) (by linarith),
    after B.start (y := y) (by linarith),
    B.high_at s (y := B.L+B.a-y) (by linarith),
    B.high_end s (y := B.t s+y-B.b s) (by linarith),
    B.high_end s (y := B.L+B.r s-y) (by linarith),
    B.low_at s (y := (B.d-y)/3) (by linarith),
    before B.last (y := y) (by linarith)]
  ring

theorem part_rear :
    EqOn (fun y => B.H (B.L+B.r s-y)) (B.R s) (Icc (B.r s) (B.e s)) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R
  rw [after (by norm_num : (-2:ℝ) < -1) (y := y) (by linarith),
    after B.start (y := y) (by linarith),
    B.high_at s (y := B.L+B.a-y) (by linarith),
    B.high_end s (y := B.t s+y-B.b s) (by linarith),
    Slide.after B.M (B.good s) (show B.r s ≤ y by linarith),
    B.high_in s (y := B.L+B.r s-y) (by linarith),
    B.low_at s (y := (B.d-y)/3) (by linarith),
    before B.last (y := y) (by linarith)]
  ring

theorem part_slow :
    EqOn (fun y => B.H ((B.d-y)/3)) (B.R s) (Icc (B.e s) B.d) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R
  rw [after (by norm_num : (-2:ℝ) < -1) (y := y) (by linarith),
    after B.start (y := y) (by linarith),
    B.high_at s (y := B.L+B.a-y) (by linarith),
    B.high_end s (y := B.t s+y-B.b s) (by linarith),
    Slide.after B.M (B.good s) (show B.r s ≤ y by linarith),
    B.high_at s (y := B.L+B.r s-y) (by linarith),
    B.low_in s (y := (B.d-y)/3) (by linarith),
    before B.last (y := y) (by linarith)]
  ring

theorem part_tail :
    EqOn (segment B.d 2 B.m 0) (B.R s) (Icc B.d 2) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,h'⟩ := B.cuts s
  obtain ⟨hy,hy'⟩ := hy
  unfold R segment
  rw [after (by norm_num : (-2:ℝ) < -1) (y := y) (by linarith),
    after B.start (y := y) (by linarith),
    B.high_at s (y := B.L+B.a-y) (by linarith),
    B.high_end s (y := B.t s+y-B.b s) (by linarith),
    Slide.after B.M (B.good s) (show B.r s ≤ y by linarith),
    B.high_at s (y := B.L+B.r s-y) (by linarith),
    B.low_start s (y := (B.d-y)/3) (by linarith)]
  ring

end Paired.Layout
