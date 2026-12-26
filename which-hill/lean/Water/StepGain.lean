import Water.OneColumn

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! The growth of the fast amplitude through its middle setting
dominates the small phase error between two prescribed rows. -/

theorem reflected_step (x : ℝ) : S (1-x) = 1-S x := by
  have hd := (smoothTransition.pos_denom x).ne'
  unfold smoothTransition
  rw [sub_sub_cancel,add_comm (expNegInvGlue (1-x))]
  field_simp
  ring

theorem gain_odds (hx : x ∈ Ioo (0:ℝ) 1) :
    S x * (1+exp (x⁻¹-(1-x)⁻¹)) = 1 := by
  have hh : exp (x⁻¹-(1-x)⁻¹) = expNegInvGlue (1-x) / expNegInvGlue x := by
    rw [expNegInvGlue,expNegInvGlue,if_neg (sub_pos.mpr hx.2).not_ge,
      if_neg hx.1.not_ge,← Real.exp_sub]
    congr 1
    ring
  have hp := (expNegInvGlue.pos_of_pos hx.1).ne'
  have hd := (smoothTransition.pos_denom x).ne'
  rw [hh,smoothTransition]
  field_simp

theorem step_below (hx : 0 < x) (hy : y ≤ 1/2) (h : x ≤ y) :
    S x * (1 + 2*(y-x)) ≤ S y := by
  have hp := hx.trans_le h
  have hq : y < 1 := by linarith
  have hd : 4*(y-x) ≤ x⁻¹ - y⁻¹ := by
    rw [show x⁻¹-y⁻¹=(y-x)/(x*y) by field_simp]
    apply (le_div_iff₀ (mul_pos hx hp)).mpr
    have hh : x*y ≤ 1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]
  let A := x⁻¹ - (1-x)⁻¹
  let B := y⁻¹ - (1-y)⁻¹
  have ha : 4*(y-x) ≤ A-B := by
    have hi := inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left h 1)
    unfold A B;linarith
  have hb : 1 + 4*(y-x) ≤ exp (A-B) := by linarith [Real.add_one_le_exp (A-B)]
  have hc : (1+4*(y-x))*exp B ≤ exp A := by rwa [Real.exp_sub,le_div_iff₀ (Real.exp_pos B)] at hb
  have e : S x * (1+exp A) = 1 := gain_odds ⟨hx,h.trans_lt hq⟩
  have f : S y * (1+exp B) = 1 := gain_odds ⟨hp,hq⟩
  have hhalf : S y ≤ 1/2 := (smoothTransition.monotone hy).trans_eq Thread.step_half
  have hj : S y * (1+exp A) ≥ 1+2*(y-x) := by
    have hh := mul_le_mul_of_nonneg_left hc (smoothTransition.nonneg y)
    have hm := mul_le_mul_of_nonneg_left hhalf (sub_nonneg.mpr h)
    linarith [congrArg (fun z : ℝ => 4*(y-x)*z) f]
  have hh := mul_le_mul_of_nonneg_left hj (smoothTransition.nonneg x)
  linarith [congrArg (fun z : ℝ => S y*z) e]


theorem step_first (hx : x ∈ Icc (0:ℝ) (1/2)) :
    2*S x ≤ 1-(1/2-x) := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,smoothTransition.zero];norm_num
  have he := step_below h (le_refl (1/2)) hx.2
  rw [Thread.step_half] at he
  have hh : 0 < 1+2*((1:ℝ)/2-x) := by linarith [hx.2]
  apply le_of_mul_le_mul_right _ hh
  nlinarith [hx.2]

theorem step_last (hx : x ∈ Icc (1/2:ℝ) 1) :
    1+(x-1/2) ≤ 2*S x := by
  have h := step_first (show 1-x ∈ Icc (0:ℝ) (1/2) by constructor <;> linarith [hx.1,hx.2])
  rw [reflected_step] at h
  linarith

theorem slopes (hu : u ∈ Icc (99:ℝ) (199/2)) (hv : v ≤ 100) (h : u < v) :
    Thread.gain u * (1+(v-u)) ≤ Thread.gain v := by
  have ha := (Thread.dial u).mpr hu.2
  rcases le_total v (199/2) with hh|hh
  · rcases hu.1.eq_or_lt with he|he
    · rw [← he,show Thread.gain 99 = 0 by simp [Thread.gain],zero_mul]
      exact (Thread.gain_bound v).1
    have hg := step_below (sub_pos.mpr he)
      (show v-99 ≤ 1/2 by linarith) (sub_le_sub_right h.le 99)
    unfold Thread.gain
    nlinarith [smoothTransition.nonneg (u-99)]
  have hb := step_first (show u-99 ∈ Icc (0:ℝ) (1/2) by
    constructor <;> linarith [hu.1,hu.2])
  have hc := step_last (show v-99 ∈ Icc (1/2:ℝ) 1 by constructor <;> linarith)
  change 2*Thread.gain u ≤ _ at hb
  change _ ≤ 2*Thread.gain v at hc
  nlinarith

end Water.Track
