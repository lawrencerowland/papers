import Detours.Pulse

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Polynomial
abbrev Jet := Plane × ℝ × Plane
abbrev dv := ContinuousLinearMap.snd ℝ ℝ ℝ
abbrev insert := ContinuousLinearMap.inl ℝ Plane (ℝ × Plane)

def lift (a : ℕ → ℝ) (p : Plane) : Jet :=
  (p,offset p.2,sin (angle a p.2),cos (angle a p.2))

def scale (q : ℝ[X]) (p : Plane) := q.eval p.2⁻¹ * expNegInvGlue p.2
def quiet {V : Type} [Zero V] (F : Jet → V) := ∀ z : Jet, z.2.1 ∉ active → F z = 0

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Jet → V} {a : ℕ → ℝ} (q : ℝ[X]) (j : ℕ)

def weighted (a : ℕ → ℝ) (q : ℝ[X]) (j : ℕ) (F : Jet → V) (p : Plane) : V :=
  (scale q p * a (cell p.2)^j) • F (lift a p)

theorem dscale (p : Plane) :
    HasFDerivAt (scale q) (scale (Last.next q) p • dv) p :=
  (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul q p.2).comp_hasFDerivAt p
    hasFDerivAt_snd

theorem dquiet (h : quiet F) : quiet (fderiv ℝ F) := by
  intro z hz
  have ho : IsOpen {p : Jet | p.2.1 ∉ active} :=
    isClosed_Icc.isOpen_compl.preimage (continuous_fst.comp continuous_snd)
  have he : F =ᶠ[𝓝 z] fun _ => (0:V) := by
    filter_upwards [ho.mem_nhds hz] with p hp
    exact h p hp
  rw [he.fderiv_eq]
  simp

/-- Even allowing any fixed power of the row frequency, half of the
exponential factor is still available to absorb inverse polynomials. -/
theorem reserve (ha : Slow a) :
    ∀ᶠ v : ℝ in 𝓝 0, expNegInvGlue v * |a (cell v)|^j ≤ expNegInvGlue (2*v) := by
  have he : ∀ᶠ v : ℝ in 𝓝[>] 0, |a (cell v)|^j ≤ exp ((cell v:ℝ)/2) :=
    (tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero).eventually (ha j)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with v hv
  rcases le_or_gt v 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h,zero_mul]
    exact expNegInvGlue.nonneg _
  apply (mul_le_mul_of_nonneg_left (hv h) (expNegInvGlue.nonneg _)).trans
  simp only [expNegInvGlue,if_neg h.not_ge,if_neg
    (show ¬2*v ≤ 0 by linarith),← Real.exp_add,Real.exp_le_exp,mul_inv]
  have hh : (cell v:ℝ) ≤ v⁻¹ := Nat.floor_le (by positivity)
  linarith

theorem at_join (ha : Slow a) (p : Plane) (hp : p.2 = 0) (hc : Continuous F) :
    HasFDerivAt (weighted a q j F) (0 : Plane →L[ℝ] V) p := by
  let u := fun z : Plane => (z.1,2*z.2)
  let r := q.comp (C 2 * X)
  have hh : HasFDerivAt (scale r) (0 : Plane →L[ℝ] ℝ) (u p) := by
    simpa only [show scale (Last.next r) (u p) = 0 by simp [scale,u,hp],zero_smul]
      using dscale r (u p)
  have hs : HasFDerivAt (fun z : Plane => q.eval z.2⁻¹ * expNegInvGlue (2*z.2))
      (0 : Plane →L[ℝ] ℝ) p := by
    have hm := hh.comp p (show DifferentiableAt ℝ u p by unfold u;fun_prop).hasFDerivAt
    have he : scale r ∘ u = fun z : Plane => q.eval z.2⁻¹ * expNegInvGlue (2*z.2) := by
      ext z
      simp only [Function.comp_apply,scale,r,u,eval_comp,eval_mul,eval_C,eval_X,mul_inv]
      rw [← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]
    rw [he,ContinuousLinearMap.zero_comp] at hm
    exact hm
  obtain ⟨K,hK⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_closedBall (0:ℝ × Plane) 1)).exists_bound_of_continuousOn hc.continuousOn
  have hb := (hasFDerivAt_iff_tendsto.mp hs).mul_const K
  simp only [hp,mul_zero,expNegInvGlue.zero,sub_zero,ContinuousLinearMap.zero_apply,zero_mul] at hb
  rw [hasFDerivAt_iff_tendsto]
  simp only [weighted,scale,hp,expNegInvGlue.zero,mul_zero,zero_mul,zero_smul,sub_zero,
    ContinuousLinearMap.zero_apply,norm_smul]
  refine Tendsto.squeeze' tendsto_const_nhds hb (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [closedBall_mem_nhds p zero_lt_one,
    (continuous_snd.tendsto p).eventually (hp.symm ▸ reserve j ha)] with z hz he
  by_cases hv : z.2 ≤ 0
  · simp only [expNegInvGlue.zero_of_nonpos hv,mul_zero,zero_mul,norm_zero,
      expNegInvGlue.zero_of_nonpos (show 2*z.2 ≤ 0 by linarith),le_refl]
  have hi : (lift a z).2 ∈ closedBall (0:ℝ × Plane) 1 := by
    have hv' := offset_mem (lt_of_not_ge hv)
    rw [mem_closedBall,dist_zero_right]
    simp only [lift,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (by rw [abs_of_nonneg hv'.1];exact hv'.2.le)
      (max_le (abs_sin_le_one _) (abs_cos_le_one _))
  have hl := hK (lift a z) ⟨hz,hi⟩
  rw [← mul_assoc]
  apply mul_le_mul _ hl (norm_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (expNegInvGlue.nonneg _)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end Waves
end Detours
