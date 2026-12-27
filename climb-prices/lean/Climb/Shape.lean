import Paired.Surveys
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


-- The lower-case Boolean is true on the hill whose first dip is deeper.
def edge (x : ℝ) := ramp (-2) (-1.6) x * ramp (-2) (-1.6) (-x)
def top (u x : ℝ) := 800 - 0.001 * (x-u)^2
def bank (x : ℝ) := 799.8 + 0.01*x
def loss (x : ℝ) := -0.05 + 15.05 * ramp (-1.6) (-1.5) x -
    4 * ramp 1.2 1.25 x - 11.05 * ramp 1.4 1.5 x
def bed (x : ℝ) := bank x - loss x
def cut (b : Bool) (x : ℝ) :=
  if b then 4 * (ramp 1.2 1.25 x - ramp 1.3 1.35 x) else 0
def pulse (r : ℝ) := ramp 0.14 0.15 r - ramp 0.15 0.16 r
def trench (b : Bool) (x r : ℝ) :=
  799.95 + (bed x - 799.95) * ramp 0 0.15 r +
    (bank x - bed x) * ramp 0.15 0.4 r - cut b x * pulse r

def raw (b : Bool) (x y : ℝ) :=
    top (-1) x * ramp (-2) (-1) y +
    (799.95 - top (-1) x) * ramp (-1) (-0.9) y +
    (trench b x (y+0.9) - 799.95) +
    (400 - bank x) * ramp (-0.5) 0 y +
    (top 1 x - 400) * ramp 0 1 y +
    (799.95 - top 1 x) * ramp 1 1.35 y +
    (trench (!b) x (y-1.35) - 799.95) -
    bank x * ramp 1.75 2 y

def hill (b : Bool) (p : Plane) := edge p.1 * raw b p.1 p.2

variable {x y a b : ℝ}

@[fun_prop] theorem edge_smooth : ContDiff ℝ ∞ edge := by unfold edge; fun_prop
@[fun_prop] theorem top_smooth (u : ℝ) : ContDiff ℝ ∞ (top u) := by unfold top; fun_prop
@[fun_prop] theorem bank_smooth : ContDiff ℝ ∞ bank := by unfold bank; fun_prop
@[fun_prop] theorem loss_smooth : ContDiff ℝ ∞ loss := by unfold loss; fun_prop
@[fun_prop] theorem bed_smooth : ContDiff ℝ ∞ bed := by unfold bed; fun_prop
@[fun_prop] theorem cut_smooth (i : Bool) : ContDiff ℝ ∞ (cut i) := by
  unfold cut
  cases i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
@[fun_prop] theorem pulse_smooth : ContDiff ℝ ∞ pulse := by unfold pulse; fun_prop
theorem smooth (i : Bool) : ContDiff ℝ ∞ (hill i) := by
  unfold hill raw trench
  fun_prop

theorem ramp_le (a b x : ℝ) : ramp a b x ≤ 1 := smoothTransition.le_one _
theorem ramp_nn (a b x : ℝ) : 0 ≤ ramp a b x := smoothTransition.nonneg _
theorem ramp_mono (h : a < b) : Monotone (ramp a b) := fun _ _ hxy =>
  smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy a)
    (sub_nonneg.mpr h.le))

theorem edge_one (h : |x| ≤ 1.6) : edge x = 1 := by
  rw [abs_le] at h
  rw [edge, after (by norm_num) h.1, after (by norm_num) (by linarith [h.2] : -1.6 ≤ -x),
      one_mul]

theorem edge_le (x : ℝ) : edge x ≤ 1 :=
  mul_le_one₀ (ramp_le ..) (ramp_nn ..) (ramp_le ..)
theorem edge_pos (h : x ∈ Ioo (-2:ℝ) 2) : 0 < edge x := by
  exact mul_pos (smoothTransition.pos_of_pos (div_pos (by linarith [h.1]) (by norm_num)))
    (smoothTransition.pos_of_pos (div_pos (by linarith [h.2]) (by norm_num)))
theorem edge_zero (h : x = -2 ∨ x = 2) : edge x = 0 := by
  rcases h with rfl|rfl
  · rw [edge, before (by norm_num) le_rfl, zero_mul]
  rw [edge, before (by norm_num) (show -(2:ℝ) ≤ -2 by norm_num), mul_zero]

theorem cut_range (i : Bool) (x : ℝ) : 0 ≤ cut i x ∧ cut i x ≤ 4 := by
  cases i
  · norm_num [cut]
  simp only [cut,if_true]
  constructor
  · apply mul_nonneg (by norm_num)
    apply sub_nonneg.mpr
    apply smoothTransition.monotone
    norm_num
    linarith
  linarith [ramp_le 1.2 1.25 x,ramp_nn 1.3 1.35 x]

theorem cut_off (i : Bool) (h : x ≤ 1.2 ∨ 1.35 ≤ x) : cut i x = 0 := by
  cases i
  · rfl
  simp only [cut,if_true]
  rcases h with h|h
  · rw [before (by norm_num) h,before (by norm_num) (show x ≤ 1.3 by linarith)]
    ring
  rw [after (by norm_num) (show 1.25 ≤ x by linarith),after (by norm_num) h]
  ring

theorem loss_edge (h : x ≤ -1.6 ∨ 1.5 ≤ x) : loss x = -0.05 := by
  unfold loss
  rcases h with h|h
  · rw [before (by norm_num) h,before (by norm_num) (show x ≤ 1.2 by linarith),
      before (by norm_num) (show x ≤ 1.4 by linarith)]
    norm_num
  rw [after (by norm_num) (show -1.5 ≤ x by linarith),
      after (by norm_num) (show 1.25 ≤ x by linarith),after (by norm_num) h]
  norm_num

theorem loss_mid (h : x ∈ Icc (-1.5:ℝ) 1.4) :
    loss x = 15 - 4 * ramp 1.2 1.25 x := by
  rw [loss, after (by norm_num) h.1, before (by norm_num) h.2]
  ring

theorem loss_range (x : ℝ) : -0.05 ≤ loss x ∧ loss x ≤ 15 := by
  unfold loss
  by_cases h : x ≤ 1.2
  · rw [before (by norm_num) h,before (by norm_num) (show x ≤ 1.4 by linarith)]
    constructor <;> linarith [ramp_nn (-1.6) (-1.5) x,ramp_le (-1.6) (-1.5) x]
  rw [after (by norm_num) (show -1.5 ≤ x by linarith)]
  constructor <;> linarith [ramp_nn 1.2 1.25 x,ramp_le 1.2 1.25 x,ramp_nn 1.4 1.5 x,ramp_le 1.4 1.5 x]

theorem cut_places {i : Bool} (h : cut i x ≠ 0) : x ∈ Ioo (1.2:ℝ) 1.35 :=
  ⟨lt_of_not_ge fun he => h (cut_off i (.inl he)), lt_of_not_ge fun he => h (cut_off i (.inr he))⟩

theorem loss_high (h : x ∈ Icc (-1.5:ℝ) 1.4) : 11 ≤ loss x := by
  rw [loss_mid h]
  linarith [ramp_le 1.2 1.25 x]

theorem off_of_le (i : Bool) (h : loss x ≤ 0) : cut i x = 0 := by
  by_contra hc
  have hp := cut_places hc
  linarith [loss_high (show x ∈ Icc (-1.5:ℝ) 1.4 from
    ⟨by linarith [hp.1],by linarith [hp.2]⟩)]

end Climb
