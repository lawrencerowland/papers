import Climb.Optimum
import Climb.Piece
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

open Climb.Ring

theorem quarter : long 0.25 < 0.1 := by
  rw [long_abs,abs_of_pos (by norm_num : (0:ℝ) < 0.25)]
  have h₀ : 4/3 ≤ Real.exp (1/3) := by linarith [Real.add_one_le_exp (1/3)]
  have h₁ : (4/3:ℝ)^8 ≤ Real.exp ((↑(8:ℕ):ℝ)*(1/3)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h₀ 8
  have h₂ : 9 * expNegInvGlue 0.25 < expNegInvGlue (1-0.25) := by
    simp only [expNegInvGlue,if_neg (show ¬(0.25:ℝ) ≤ 0 by norm_num),
      if_neg (show ¬(1:ℝ)-0.25 ≤ 0 by norm_num)]
    rw [← lt_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    exact (lt_of_lt_of_le (by norm_num : (9:ℝ) < (4/3:ℝ)^8) h₁).trans_le
      (Real.exp_le_exp.mpr (by norm_num))
  unfold smoothTransition
  rw [div_lt_iff₀ (smoothTransition.pos_denom _)]
  linarith

theorem third : long (1/3) < 0.2 := by
  rw [long_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
  have h₀ : 9/8 ≤ Real.exp (1/8) := by linarith [Real.add_one_le_exp (1/8)]
  have h₁ : (9/8:ℝ)^12 ≤ Real.exp ((↑(12:ℕ):ℝ)*(1/8)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h₀ 12
  have h₂ : 4 * expNegInvGlue (1/3) < expNegInvGlue (1-1/3) := by
    simp only [expNegInvGlue,if_neg (show ¬(1:ℝ)/3 ≤ 0 by norm_num),
      if_neg (show ¬(1:ℝ)-1/3 ≤ 0 by norm_num)]
    rw [← lt_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    exact (lt_of_lt_of_le (by norm_num : (4:ℝ) < (9/8:ℝ)^12) h₁).trans_le
      (Real.exp_le_exp.mpr (by norm_num))
  unfold smoothTransition
  rw [div_lt_iff₀ (smoothTransition.pos_denom _)]
  linarith

end Climb.Map
