import Detours.ReadingTimes

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {n : ℕ}

theorem weight (hn : 0 < n) : expNegInvGlue (edge n/2) = exp (-8*n) := by
  rw [expNegInvGlue,if_neg (half_pos (positive hn)).not_ge,edge,within,add_zero]
  congr 1
  rw [inv_div,one_div,div_inv_eq_mul];ring

theorem bigger (hn : 0 < n) : 200*exp (-8*n) ≤ slack n := by
  rw [← weight hn,slack,smoothTransition,← mul_div_assoc,le_div_iff₀
    (smoothTransition.pos_denom _),mul_comm 400,mul_comm 200,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (expNegInvGlue.nonneg _)
  linarith [glue_le_one (edge n/2),glue_le_one (1-edge n/2)]

theorem smaller (n : ℕ) : slack (n+1) ≤ 100*exp (-8*n) := by
  let z := edge (n+1)/2
  have hz : z ≤ 1/2 := by
    unfold z edge within
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    push_cast;linarith
  have h : exp (-2) ≤ expNegInvGlue (1-z) := by
    have he : expNegInvGlue (1/2) = exp (-2) := by norm_num [expNegInvGlue]
    rw [← he]
    exact expNegInvGlue.monotone (by linarith)
  have hb : 4 ≤ exp 6 := by linarith [Real.add_one_le_exp 6]
  have ha : 400*exp (-8*((n:ℝ)+1)) ≤ (100*exp (-8*n))*exp (-2) := by
    rw [show -8*((n:ℝ)+1) = -8*n + (-2) - 6 by ring,Real.exp_sub,Real.exp_add,
      ← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
    calc
      _ = 100*exp (-8*n)*exp (-2)*4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  rw [slack,smoothTransition,← mul_div_assoc,div_le_iff₀ (smoothTransition.pos_denom _),
    weight (Nat.succ_pos n),Nat.cast_succ]
  exact ha.trans (mul_le_mul_of_nonneg_left (h.trans
    (le_add_of_nonneg_left (Real.exp_pos _).le)) (by positivity))

theorem gap_exp (hn : 0 < n) : exp (-8*n) ≤ slack n - slack (n+1) := by
  linarith [bigger hn,smaller n,Real.exp_pos (-8*n)]

theorem shrink (hn : 0 < n) : slack (n+1) < slack n :=
  sub_pos.mp ((Real.exp_pos _).trans_le (gap_exp hn))

end Collection
end Detours
