import Water.Number

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LogRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! A smooth margin for the finite approach to a slowly moving
centre. Its size and rate will be used in Margin, Foothold and Cogs. -/

def invSq (t : ℝ) := (1+t^2)⁻¹
def swing (t : ℝ) := t * invSq t
def extraWidth (t : ℝ) := 2*swing t
def slow (y : ℝ) := -log y

theorem unit_inv (t : ℝ) : invSq t ∈ Ioc (0:ℝ) 1 := by
  unfold invSq
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])⟩

theorem swing_bound (t : ℝ) : |swing t| ≤ 1/2 := by
  rw [swing,invSq,← div_eq_mul_inv,abs_div,abs_of_pos (by positivity : 0 < 1+t^2)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|t|-1),sq_abs t]

theorem inv_rate (t : ℝ) : HasDerivAt invSq (-2*swing t*invSq t) t := by
  have h := (((hasDerivAt_id' t).fun_pow 2).const_add (1:ℝ)).fun_inv
    (by positivity)
  convert h using 1
  dsimp [swing,invSq]
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem swing_rate (t : ℝ) : HasDerivAt swing (invSq t - 2*swing t^2) t := by
  convert (hasDerivAt_id' t).fun_mul (inv_rate t) using 1
  unfold swing
  ring

theorem slow_rate (hy : y ≠ 0) : HasDerivAt slow (-y⁻¹) y := (hasDerivAt_log hy).neg

theorem runs : Tendsto slow (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

theorem width_pos (ht : 0 < t) : 0 < extraWidth t := by
  unfold extraWidth swing invSq
  positivity

theorem width_limit : Tendsto extraWidth atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := (2:ℝ)) tendsto_id)
    ((eventually_gt_atTop 0).mono fun t ht => (width_pos ht).le) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  show extraWidth t ≤ 2/t
  unfold extraWidth swing invSq
  field_simp
  linarith

end Water.LogRidge
