import Climb.Levels
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η : ℝ} {b : Bool} {k : ℕ}

theorem centre_range (k : ℕ) (t : ℝ) : centre k t ∈ Icc (0:ℝ) 0.8 := by
  unfold centre
  constructor <;> linarith [Real.neg_one_le_cos (phase k t),Real.cos_le_one (phase k t)]
theorem centre_small (k : ℕ) (t : ℝ) : |centre k t| ≤ 1.2 :=
  abs_le.mpr ⟨by linarith [(centre_range k t).1],by linarith [(centre_range k t).2]⟩

theorem centre_before (k : ℕ) (h : t ≤ 0.25) : centre k t = 0 := by
  simp [centre,phase,l3 h]
theorem centre_after (k : ℕ) (h : 0.35 ≤ t) : centre k t = 0 := by
  rw [centre,phase,h3 h,mul_one,mul_comm (2*π),Real.cos_nat_mul_two_pi]
  ring
theorem centre_fixed (t : ℝ) : centre 0 t = 0 := by simp [centre,phase]

theorem window_left (h : y ≤ 0) : window y = 0 := before (by norm_num) h
theorem window_right (h : 1/15 ≤ y) : window y = 1 := after (by norm_num) h
theorem window_range (y : ℝ) : window y ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem bump_at : bump 0 = 1 := by
  rw [bump,before (by norm_num) (by norm_num : (0:ℝ)^2 ≤ 0)]
  ring

theorem bump_off (h : 0.05 ≤ |x|) : bump x = 0 := by
  rw [bump,after (by norm_num) (show 0.0025 ≤ x^2 by nlinarith [sq_abs x]),sub_self]
theorem bump_range (x : ℝ) : bump x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (ramp_le ..),sub_le_self _ (ramp_nn ..)⟩

theorem bump_grows {X : ℝ} (h : |x| < 0.05) (hx : |X| < |x|) : bump x < bump X := by
  have hh : X^2 < x^2 := by nlinarith [sq_abs x,sq_abs X,abs_nonneg X]
  have hm : x^2 ≤ 0.0025 := by nlinarith [sq_abs x,abs_nonneg x]
  exact sub_lt_sub_left (ramp_strict (by norm_num) ⟨sq_nonneg X,hh.le.trans hm⟩
    ⟨sq_nonneg x,hm⟩ hh) _

theorem lift_range (b : Bool) (x y : ℝ) : lift b x y ∈ Icc (0:ℝ) 1 := by
  cases b
  · norm_num [lift]
  exact ⟨mul_nonneg (bump_range _).1 (window_range _).1,
    mul_le_one₀ (bump_range _).2 (window_range _).1 (window_range _).2⟩

theorem opening_range (k : ℕ) (x y t : ℝ) : openCost k x y t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (mul_le_one₀ (bump_range _).2 (window_range _).1 (window_range _).2),
    sub_le_self _ (mul_nonneg (bump_range _).1 (window_range _).1)⟩
theorem back (k : ℕ) (x t : ℝ) (hy : y ≤ 0) : openCost k x y t = 1 := by
  simp [openCost,window_left hy]
theorem away (k : ℕ) (x y t : ℝ) (h : 0.05 ≤ |x-centre k t|) : openCost k x y t = 1 := by
  simp [openCost,bump_off h]
theorem in_gap (h : openCost k x y t ≠ 1) :
    0 < y ∧ |x-centre k t| < 0.05 ∧ |x| < 1.2 := by
  have hx := lt_of_not_ge fun hu => h (away _ _ _ _ hu)
  have hc := centre_range k t
  exact ⟨lt_of_not_ge fun hy => h (back _ _ _ hy),hx,
    abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1,hc.1],by linarith [(abs_lt.mp hx).2,hc.2]⟩⟩
theorem free (k : ℕ) (t : ℝ) (hy : 1/15 ≤ y) : openCost k (centre k t) y t = 0 := by
  simp [openCost,window_right hy,bump_at]

theorem pitch_range (hx : x ∈ strip) (hy : |y| ≤ 1) : |pitch x y| ≤ 1 := by
  rw [pitch,abs_mul]
  have h : |1-x^2/8| ≤ 1 := abs_le.mpr ⟨by nlinarith [hx.1,hx.2],by nlinarith [sq_nonneg x]⟩
  exact mul_le_one₀ hy (abs_nonneg _) h

theorem tilt_range (he : Small η) (hx : x ∈ strip) (hy : |y| ≤ 1) (t : ℝ) :
    tilt η x y t ∈ Icc (1-η) (1+η) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (pitch_range hx hy)
  have hh := mul_nonneg he.1.le (b5 t).1
  unfold tilt
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu hh,
    mul_le_mul_of_nonneg_left hl hh,mul_le_of_le_one_right he.1.le (b5 t).2]

theorem tilt_pos (he : Small η) (hx : x ∈ strip) (hy : |y| ≤ 1) (t : ℝ) :
    0 < tilt η x y t := by linarith [(tilt_range he hx hy t).1,he.2]
theorem tilt_off (η x y : ℝ) (ht : t ≤ 0.4) : tilt η x y t = 1 := by
  simp [tilt,l5 ht]

end Climb.Ring
