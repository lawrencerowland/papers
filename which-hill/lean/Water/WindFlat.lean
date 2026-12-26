import Paired.Choices

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

/-! A flat factor makes arbitrary smooth dependence on a rotating
phase smooth across the entire joining line. Reuse mathlib's
derivative of a polynomial times expNegInvGlue. -/

open Polynomial Metric
abbrev Space := Plane × ℝ
abbrev Z := Space × Plane
abbrev dy := ContinuousLinearMap.snd ℝ Plane ℝ
abbrev du := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
abbrev put := ContinuousLinearMap.inl ℝ Space Plane

def phase (a : ℝ) (p : Space) := a*(p.1.1*p.2⁻¹)
def xyz (a : ℝ) (p : Space) : Z := (p,sin (phase a p),cos (phase a p))
def turn (a : ℝ) (z : Z) : Space →L[ℝ] Z :=
  (z.1.2 • du - z.1.1.1 • dy).smulRight (0,a*z.2.2,-a*z.2.1)
def scaleAt (q : ℝ[X]) (p : Space) := q.eval p.2⁻¹ * expNegInvGlue p.2
def next (q : ℝ[X]) := X^2 * (q - derivative q)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (q : ℝ[X]) {φ : Z → V} (p : Space)

def scaled (a : ℝ) (q : ℝ[X]) (φ : Z → V) (p : Space) :=
  scaleAt q p • φ (xyz a p)

theorem slope : HasFDerivAt (scaleAt q) (scaleAt (next q) p • dy) p :=
  (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul q p.2).comp_hasFDerivAt p
    hasFDerivAt_snd

theorem zero_slope (hp : p.2 = 0) (h : Continuous φ) :
    HasFDerivAt (scaled a q φ) (0 : Space →L[ℝ] V) p := by
  have hh : HasFDerivAt (scaleAt q) (0 : Space →L[ℝ] ℝ) p := by
    simpa only [show scaleAt (next q) p = 0 by simp [scaleAt,hp],zero_smul] using slope q p
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_closedBall (0:Plane) 1)).exists_bound_of_continuousOn (f := φ) h.continuousOn
  have hb := (hasFDerivAt_iff_tendsto.mp hh).mul_const C
  rw [zero_mul] at hb
  have he : scaleAt q p = 0 := by simp [scaleAt,hp]
  simp only [he,ContinuousLinearMap.zero_apply,sub_zero] at hb
  rw [hasFDerivAt_iff_tendsto]
  simp only [scaled,he,zero_smul,sub_zero,ContinuousLinearMap.zero_apply,norm_smul]
  refine Tendsto.squeeze' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [closedBall_mem_nhds p zero_lt_one] with u hu
  have hi : (sin (phase a u),cos (phase a u)) ∈ closedBall (0:Plane) 1 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (abs_sin_le_one _) (abs_cos_le_one _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC (xyz a u) ⟨hu,hi⟩) (by positivity)


theorem dxyz (hp : p.2 ≠ 0) :
    HasFDerivAt (xyz a) (put + p.2⁻¹^2 • turn a (xyz a p)) p := by
  have hu : HasFDerivAt (fun z : Space => z.1.1) du p :=
    hasFDerivAt_fst.comp p hasFDerivAt_fst
  have h := (hu.mul ((hasDerivAt_inv hp).comp_hasFDerivAt p
    (show HasFDerivAt Prod.snd dy p by exact hasFDerivAt_snd))).const_mul a
  convert (hasFDerivAt_id p).prodMk (h.sin.prodMk h.cos) using 1
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [turn,xyz,put,dy,du,phase] <;> field_simp <;> ring

theorem step (h : ContDiff ℝ ∞ φ) :
    HasFDerivAt (scaled a q φ)
      (scaled a q (fun z => (fderiv ℝ φ z).comp put) p +
       scaled a (X^2*q) (fun z => (fderiv ℝ φ z).comp (turn a z)) p +
       scaled a (next q) (fun z => dy.smulRight (φ z)) p) p := by
  by_cases hp : p.2 = 0
  · simpa only [scaled,scaleAt,hp,expNegInvGlue.zero,mul_zero,zero_smul,add_zero] using
      zero_slope a q p hp h.continuous
  have he := ((h.differentiable (by simp) (xyz a p)).hasFDerivAt).comp p (dxyz a p hp)
  convert (slope q p).smul he using 1
  apply ContinuousLinearMap.ext; intro v
  simp only [scaled,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,
    Function.comp_apply,smul_eq_mul,scaleAt,eval_mul,eval_pow,eval_X]
  module


theorem flat_nat (n : ℕ) (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ n (scaled a q φ) := by
  induction n generalizing V q with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (scaled a q φ)
      from fun p => (step a q p h).differentiableAt).continuous
  | succ n ih =>
    rw [show ((n+1:ℕ) : WithTop ℕ∞) = n+1 from rfl]
    refine contDiff_succ_iff_fderiv.mpr ⟨fun p => (step a q p h).differentiableAt,by simp,?_⟩
    have he := fun p => (step a q p h).fderiv
    rw [funext he]
    have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.fderiv_right (by simp)
    have ht : ContDiff ℝ ∞ (turn a) := by unfold turn;apply ContDiff.smulRight <;> fun_prop
    exact ((ih q (hd.clm_comp contDiff_const)).add
      (ih (X^2*q) (hd.clm_comp ht))).add
      (ih (next q) (contDiff_const.smulRight h))

theorem damp (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : Space => expNegInvGlue p.2 • φ (xyz a p)) := by
  have hh : ContDiff ℝ ∞ (scaled a 1 φ) :=
    contDiff_infty.mpr fun n => flat_nat a 1 n h
  unfold scaled scaleAt at hh
  simpa using hh


theorem oscillate {F : Z → ℝ} (h : ContDiff ℝ ∞ F) (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (fun p : Space => smoothTransition (b*p.2) * F (xyz 1 p)) := by
  let g : Z → ℝ := fun z => F ((z.1.1,z.1.2/b),z.2)
  have hg : ContDiff ℝ ∞ g := h.comp
    (show ContDiff ℝ ∞ (fun z : Z => ((z.1.1,z.1.2/b),z.2)) from by fun_prop)
  have ht : ContDiff ℝ ∞ (fun p : Space => (p.1,b*p.2)) := by fun_prop
  have he : ContDiff ℝ ∞ (fun p : Space =>
      expNegInvGlue (b*p.2) + expNegInvGlue (1-b*p.2)) := by fun_prop
  have hu := ((damp b hg).comp ht).div he (fun z => (smoothTransition.pos_denom _).ne')
  convert hu using 1
  ext p
  simp only [smoothTransition,Function.comp_apply,smul_eq_mul,g,xyz,phase,one_mul,
    mul_div_cancel_left₀ _ hb.ne',mul_inv]
  rw [show b*(p.1.1*(b⁻¹*p.2⁻¹)) = p.1.1*p.2⁻¹ by field_simp]
  ring

end Water.Last
