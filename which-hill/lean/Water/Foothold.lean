import Water.Margin

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open LogRidge (swing invSq slow runs)

theorem late_offset (u : ℝ) :
    ∀ᶠ t in atTop, |offset u (margin t)| ≤ 1-margin t := by
  by_cases hu : u ≤ 98
  · filter_upwards [margin_limit.eventually (gt_mem_nhds zero_lt_one)] with t ht
    rw [offset,if_pos hu,abs_le]
    constructor <;> linarith
  filter_upwards [margin_limit.eventually (gt_mem_nhds
    (sub_pos.mpr (gain_lt (lt_of_not_ge hu))))] with t ht
  rw [offset,if_neg hu,abs_neg,abs_of_nonneg (gain_bound _).1]
  linarith

theorem room (u : ℝ) :
    ∀ᶠ t in atTop, ∀ b : ℝ, |b| ≤ 1 →
       exp (-(t/3)) ≤ readOff u (swing t,b) := by
  filter_upwards [late_offset u,margin_limit.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_ge_atTop (2:ℝ)] with t he hj ht
  intro b h
  have hp := margin_pos (by linarith : 0 < t)
  have hc : (margin t)⁻¹ ≤ t/3 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    unfold margin swing invSq
    field_simp
    nlinarith
  refine le_trans (exp_le_exp.mpr (neg_le_neg hc))
    ((Thread.step_small ⟨hp,hj.le⟩).1.trans ?_)
  apply smoothTransition.monotone
  change margin t ≤ 1-256*(offset u (margin t)*b/16)^2
  have ha : |offset u (margin t)*b| ≤ 1-margin t := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans he
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hb
  nlinarith [mul_nonneg hp.le (show 0 ≤ 1-margin t by linarith)]

theorem half_log (hy : 0 < y) : √y = exp (-(slow y/2)) := by
  refine (sqrt_eq_iff_eq_sq hy.le (exp_pos _).le).mpr ?_
  rw [sq,← exp_add,slow,show -(-log y/2)+ -(-log y/2) = log y by ring,exp_log hy]

theorem ample (u C : ℝ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), C*√y ≤ sample u y := by
  filter_upwards [self_mem_nhdsWithin,runs.eventually (room u),
    runs.eventually (eventually_ge_atTop (6*C))] with y hy hr he
  have hp : 0 < y := hy
  refine le_trans ?_ (hr _ (abs_sin_le_one _))
  calc
    C*√y ≤ exp (slow y/6)*√y :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (slow y/6)]) (sqrt_nonneg _)
    _ = exp (-(slow y/3)) := by
      rw [half_log hp,← exp_add]
      congr 1
      ring

end Water.RootRidge
