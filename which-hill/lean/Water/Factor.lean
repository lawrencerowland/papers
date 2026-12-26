import Water.ScaleCost

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Echo (den den_pos den_smooth q q_smooth q_zero q_pos q_exp
  base base_zero base_smooth correction crest_smooth crest_pos)

/-! Separate the exponential loss from smooth factors that are bounded
on a fixed interval. No estimate of the largest derivative is needed. -/

theorem transition_factor : ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1,
    deriv S s * s^2 ≤ C * S s := by
  let k := fun s : ℝ => 1 + s^2 * deriv den s / den s
  have hk : Continuous k :=
    continuous_const.add (((continuous_id.pow 2).mul
      (den_smooth.continuous_deriv (by simp))).div den_smooth.continuous
        (fun s => (den_pos s).ne'))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hk.continuousOn
  refine ⟨max 1 C,le_max_left ..,fun s hs => ?_⟩
  have h := hC s ⟨hs.1.le,hs.2⟩
  rw [norm_eq_abs] at h
  have ht (r : ℝ) : S r = expNegInvGlue r * den r := by
    rw [smoothTransition,div_eq_mul_inv,den]
  have hd : HasDerivAt S (s⁻¹^2*expNegInvGlue s * den s +
      expNegInvGlue s * deriv den s) s := by
    rw [funext ht]
    exact (glue_deriv s).fun_mul (den_smooth.differentiable (by simp) s).hasDerivAt
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((le_abs_self (k s)).trans (h.trans (le_max_right ..))) (smoothTransition.nonneg s))
  rw [hd.deriv,ht]
  have hp := hs.1
  have hp' := den_pos s
  unfold k
  field_simp

def residual (y : ℝ) :=
  2 * deriv q y * (400*q y^5*den (y/2)) + deriv base y

theorem split_cost (y : ℝ) : correction y = q y*residual y := by
  unfold correction residual base
  ring

theorem residual_limit : Continuous residual ∧ residual 0 = 0 := by
  have hc := q_smooth.continuous
  have hd := q_smooth.continuous_deriv (by simp)
  have hh := base_smooth.continuous_deriv (by simp)
  have hm : Continuous fun y : ℝ => den (y/2) := den_smooth.continuous.comp
    (continuous_id.div_const 2)
  refine ⟨?_,?_⟩
  · unfold residual;fun_prop
  have hp := (q_smooth.differentiable (by simp) 0).hasDerivAt
  have he := ((den_smooth.comp (show ContDiff ℝ ∞ (fun y : ℝ => y/2) by fun_prop)).differentiable
    (by simp) 0).hasDerivAt
  have hb : HasDerivAt base 0 0 := by
    simpa using ((hp.fun_pow 6).const_mul 400).fun_mul he
  simp [residual,hb.deriv]

theorem near_cost :
    ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < Echo.crest y ∧ 0 < deriv Echo.crest y ∧
      correction y ≤ q y * Echo.crest y := by
  have hd : 0 < deriv Echo.crest 0 := by
    rw [Echo.crest_at_zero.deriv]
    exact mul_pos (by norm_num) (den_pos _)
  have hj : 0 < Echo.crest 0 - residual 0 := by rw [residual_limit.2,sub_zero];exact crest_pos
  have hc := crest_smooth.continuous
  filter_upwards [self_mem_nhdsWithin,
    (hc.continuousWithinAt (x:=0)).eventually (lt_mem_nhds crest_pos),
    ((hc.sub residual_limit.1).continuousWithinAt (x := 0)).eventually (lt_mem_nhds hj),
    ((crest_smooth.continuous_deriv (by simp)).continuousWithinAt (x := 0)).eventually
      (lt_mem_nhds hd)] with y hy hz hj' hd'
  change 0 < Echo.crest y - residual y at hj'
  exact ⟨hz,hd',(split_cost y).le.trans (mul_le_mul_of_nonneg_left
    (sub_pos.mp hj').le (q_pos hy).le)⟩

end Water.Fare
