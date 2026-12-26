import Water.RootClock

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

open Polynomial Metric

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (P : ℝ[X]) {φ : Atlas → V} (p : Space)

theorem flat_origin (hp : p.2 = 0) (h : Continuous φ) :
    HasFDerivAt (faded a P φ) (0 : Space →L[ℝ] V) p := by
  have hh : HasFDerivAt (scaleAt P) (0 : Space →L[ℝ] ℝ) p := by
    simpa only [show scaleAt (next P) p = 0 by simp [scaleAt,hp],zero_smul] using slope P p
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_closedBall (0:Hands) 1)).exists_bound_of_continuousOn (f := φ) h.continuousOn
  have hb := (hasFDerivAt_iff_tendsto.mp hh).mul_const C
  rw [zero_mul] at hb
  have he : scaleAt P p = 0 := by simp [scaleAt,hp]
  simp only [he,ContinuousLinearMap.zero_apply,sub_zero] at hb
  rw [hasFDerivAt_iff_tendsto]
  simp only [faded,he,zero_smul,sub_zero,ContinuousLinearMap.zero_apply,norm_smul]
  refine Tendsto.squeeze' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => by positivity) ?_
  have hs : ∀ᶠ u : Space in 𝓝 p, u.2/a < 1 :=
    (continuous_snd.div_const a).continuousAt.eventually
      (gt_mem_nhds (show p.2/a < 1 by rw [hp,zero_div];exact zero_lt_one))
  filter_upwards [closedBall_mem_nhds p zero_lt_one,hs] with u hu hy
  have hi := bounded hy.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC (state a u) ⟨hu,hi⟩) (by positivity)


theorem step (ha : 0 < a) (h : ContDiff ℝ ∞ φ) :
    HasFDerivAt (faded a P φ)
      (faded a P (fun z => (fderiv ℝ φ z).comp includeBase) p +
       faded a (X^2*P) (fun z => (fderiv ℝ φ z).comp (rotate a z)) p +
       faded a (next P) (fun z => dy.smulRight (φ z)) p) p := by
  by_cases hp : p.2 = 0
  · simpa only [faded,scaleAt,hp,expNegInvGlue.zero,mul_zero,zero_smul,add_zero] using
      flat_origin a P p hp h.continuous
  have he := ((h.differentiable (by simp) (state a p)).hasFDerivAt).comp p (dstate a p ha hp)
  convert (slope P p).smul he using 1
  apply ContinuousLinearMap.ext; intro v
  simp only [faded,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,
    Function.comp_apply,smul_eq_mul,scaleAt,eval_mul,eval_pow,eval_X]
  module


theorem flat_nat (ha : 0 < a) (n : ℕ) (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ n (faded a P φ) := by
  induction n generalizing V P with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (faded a P φ)
      from fun p => (step a P p ha h).differentiableAt).continuous
  | succ n ih =>
    rw [show ((n+1:ℕ) : WithTop ℕ∞) = n+1 from rfl]
    refine contDiff_succ_iff_fderiv.mpr ⟨fun p => (step a P p ha h).differentiableAt,by simp,?_⟩
    have he := fun p => (step a P p ha h).fderiv
    rw [funext he]
    have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.fderiv_right (by simp)
    have ht : ContDiff ℝ ∞ (rotate a) := by
      unfold rotate
      apply ContDiff.smulRight <;> fun_prop
    exact ((ih P (hd.clm_comp contDiff_const)).add
      (ih (X^2*P) (hd.clm_comp ht))).add
      (ih (next P) (contDiff_const.smulRight h))

theorem damp (ha : 0 < a) (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : Space => expNegInvGlue p.2 • φ (state a p)) := by
  have hh : ContDiff ℝ ∞ (faded a 1 φ) :=
    contDiff_infty.mpr fun n => flat_nat a 1 ha n h
  unfold faded scaleAt at hh
  simpa using hh


theorem oscillate {F : Atlas → ℝ} (h : ContDiff ℝ ∞ F) (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (fun p : Space => smoothTransition (b*p.2) * F (state 1 p)) := by
  let g : Atlas → ℝ := fun z => F ((z.1.1,z.1.2/b),z.2)
  have hg : ContDiff ℝ ∞ g := h.comp
    (show ContDiff ℝ ∞ (fun z : Atlas => ((z.1.1,z.1.2/b),z.2)) from by fun_prop)
  have ht : ContDiff ℝ ∞ (fun p : Space => (p.1,b*p.2)) := by fun_prop
  have he : ContDiff ℝ ∞ (fun p : Space =>
      expNegInvGlue (b*p.2) + expNegInvGlue (1-b*p.2)) := by fun_prop
  have hu := ((damp b hb hg).comp ht).div he (fun z => (smoothTransition.pos_denom _).ne')
  convert hu using 1
  ext p
  simp only [smoothTransition,Function.comp_apply,smul_eq_mul,g,state,div_one,
    mul_div_cancel_left₀ _ hb.ne']
  ring

end Water.RootRidge
