import Detours.Damp

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Polynomial

def drift : Plane →L[ℝ] Jet := dv.smulRight (0,-1,0)
def rotate (z : Jet) : Plane →L[ℝ] Jet :=
  dv.smulRight (0,0,-deriv curve z.2.1 * z.2.2.2,deriv curve z.2.1 * z.2.2.1)

theorem rotate_smooth : ContDiff ℝ ∞ rotate := by
  have h : ContDiff ℝ ∞ (deriv curve) := by
    have ht := curve_smooth.fderiv_right (m := ∞) (by simp)
    exact ht.clm_apply (contDiff_const (c := (1:ℝ)))
  unfold rotate
  apply ContDiff.smulRight <;> fun_prop

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Jet → V} {a : ℕ → ℝ} (q : ℝ[X]) (j : ℕ) (p : Plane)

theorem dlift (a : ℕ → ℝ) (hp : 0 < p.2) (hc : ∀ᶠ u in 𝓝 p.2, cell u = cell p.2) :
    HasFDerivAt (lift a)
      (insert + p.2⁻¹^2 • drift +
        (p.2⁻¹^2 * a (cell p.2)) • rotate (lift a p)) p := by
  have h : HasFDerivAt (fun z : Plane => offset z.2)
      ((-(p.2⁻¹^2)) • dv) p := by
    have h₁ := ((hasDerivAt_inv hp.ne').comp_hasFDerivAt p
      (show HasFDerivAt Prod.snd dv p from hasFDerivAt_snd)).sub_const (cell p.2:ℝ)
    rw [inv_pow]
    apply HasFDerivAt.congr_of_eventuallyEq h₁
    filter_upwards [(continuous_snd.tendsto p).eventually hc] with z hz
    simp only [Function.comp_apply,offset,hz]
  have hd := ((curve_smooth.differentiable (by simp) (offset p.2)).hasDerivAt.comp_hasFDerivAt
      p h).const_mul (a (cell p.2))
  have he : (fun z : Plane => angle a z.2) =ᶠ[𝓝 p]
      fun z => a (cell p.2) * curve (offset z.2) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hc] with z hz
    rw [angle,hz]
  have hh := hd.congr_of_eventuallyEq he
  convert (hasFDerivAt_id p).prodMk (h.prodMk (hh.sin.prodMk hh.cos)) using 1
  apply ContinuousLinearMap.ext;intro z
  ext <;> simp [insert,dv,drift,rotate,lift] <;> ring

theorem glue_step (ha : Slow a) (h : ContDiff ℝ ∞ F) (hu : quiet F) :
    HasFDerivAt (weighted a q j F)
      (weighted a q j (fun z => (fderiv ℝ F z).comp insert) p +
       weighted a (X^2*q) j (fun z => (fderiv ℝ F z).comp drift) p +
       weighted a (X^2*q) (j+1) (fun z => (fderiv ℝ F z).comp (rotate z)) p +
       weighted a (Last.next q) j (fun z => dv.smulRight (F z)) p) p := by
  rcases lt_trichotomy p.2 0 with hn|he|hp
  · have hz : weighted a q j F =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const hn] with z hz
      simp [weighted,scale,expNegInvGlue.zero_of_nonpos hz.le]
    simp only [weighted,scale,expNegInvGlue.zero_of_nonpos hn.le,mul_zero,zero_mul,zero_smul,add_zero]
    exact hz.hasFDerivAt_iff.mpr (hasFDerivAt_const _ _)
  · simpa only [weighted,scale,he,expNegInvGlue.zero,mul_zero,zero_mul,zero_smul,add_zero]
      using at_join q j ha p he h.continuous
  rcases local_cell hp with hc|hc
  · have hm := ((h.differentiable (by simp) (lift a p)).hasFDerivAt).comp p (dlift p a hp hc)
    have hh : HasFDerivAt (fun z : Plane => scale q z * a (cell z.2)^j)
        ((a (cell p.2)^j) • (scale (Last.next q) p • dv)) p := by
      apply HasFDerivAt.congr_of_eventuallyEq ((dscale q p).mul_const _)
      filter_upwards [(continuous_snd.tendsto p).eventually hc] with z hz
      rw [hz]
    convert hh.smul hm using 1
    apply ContinuousLinearMap.ext;intro z
    simp only [weighted,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,
      Function.comp_apply,smul_eq_mul,scale,eval_mul,eval_pow,eval_X,pow_succ (a _)]
    module
  have hz : weighted a q j F =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(continuous_snd.tendsto p).eventually hc] with z hz
    simp [weighted,hu (lift a z) hz]
  have h₁ := hu (lift a p) hc.self_of_nhds
  have h₂ := dquiet hu (lift a p) hc.self_of_nhds
  have he : HasFDerivAt (weighted a q j F) (0 : Plane →L[ℝ] V) p := hz.hasFDerivAt_iff.mpr (hasFDerivAt_const _ _)
  have h₃ : dv.smulRight (0:V) = 0 := by apply ContinuousLinearMap.ext;intro r;simp
  simpa [weighted,h₁,h₂,h₃] using he


theorem flat (ha : Slow a) (n : ℕ) (h : ContDiff ℝ ∞ F) (hu : quiet F) :
    ContDiff ℝ n (weighted a q j F) := by
  induction n generalizing V q j with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (weighted a q j F)
      from fun p => (glue_step q j p ha h hu).differentiableAt).continuous
  | succ n ih =>
    rw [show ((n+1:ℕ) : WithTop ℕ∞) = n+1 from rfl]
    refine contDiff_succ_iff_fderiv.mpr
      ⟨fun p => (glue_step q j p ha h hu).differentiableAt,by simp,?_⟩
    rw [funext fun p => (glue_step q j p ha h hu).fderiv]
    have hd : ContDiff ℝ ∞ (fderiv ℝ F) := h.fderiv_right (by simp)
    refine ContDiff.add (ContDiff.add (ContDiff.add ?_ ?_) ?_) ?_
    · exact ih q j (hd.clm_comp contDiff_const)
        (fun z hz => by simp [dquiet hu z hz])
    · exact ih _ j (hd.clm_comp contDiff_const)
        (fun z hz => by simp [dquiet hu z hz])
    · exact ih _ _ (hd.clm_comp rotate_smooth)
        (fun z hz => by simp [dquiet hu z hz])
    exact ih _ j (contDiff_const.smulRight h) (fun z hz => by simp only [hu z hz];apply ContinuousLinearMap.ext;intro r;simp)

theorem damped (ha : Slow a) (h : ContDiff ℝ ∞ F) (hu : quiet F) :
    ContDiff ℝ ∞ (fun p : Plane => expNegInvGlue p.2 • F (lift a p)) := by
  have hh : ContDiff ℝ ∞ (weighted a 1 0 F) :=
    contDiff_infty.mpr fun n => flat 1 0 ha n h hu
  unfold weighted scale at hh
  simpa using hh

end Waves
end Detours
