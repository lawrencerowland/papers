import Water.Stitch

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


open Echo (den q base)
open Metric

/-! The tail height minus 400 m is A(t)² times a smooth function of
(t, gain, sin(1/t)). Its derivative is A(t) times a continuous
function of (t, gain, sin(1/t), cos(1/t)), bounded on a fixed box. -/

abbrev Box := Plane × ℝ
def faint (t : ℝ) := expNegInvGlue (8*t^2)
def smoothPart (p : Box) := bump ((4*p.1.1^2-1/16)*p.1.2*p.2) *
  Echo.crest (p.1.1^2) - q (p.1.1^2)*base (p.1.1^2)
def clockBox (u t : ℝ) : Box := ((t,gain u),sin t⁻¹)
def smallHeight (u t : ℝ) := 400 + faint t ^ 2 * smoothPart (clockBox u t)
def rapid (p : Box × ℝ) : Box := ((p.1.1.1^2,0),-p.2)
def smoothRate (p : Box × ℝ) := fderiv ℝ smoothPart p.1 (rapid p)
def damp (t : ℝ) := 64*t^2*deriv expNegInvGlue (8*t^2)
def factorRate (p : Box × ℝ) :=
  2 * deriv faint p.1.1.1 * smoothPart p.1 + damp p.1.1.1 * smoothRate p

theorem faint_smooth : ContDiff ℝ ∞ faint := by unfold faint;fun_prop
theorem part_smooth : ContDiff ℝ ∞ smoothPart := by
  have h₁ := Echo.crest_smooth
  have h₂ := Echo.q_smooth
  have h₃ := Echo.base_smooth
  unfold smoothPart bump
  fun_prop

theorem faint_exp (ht : 0 < t) : faint t = exp (-(8*t^2)⁻¹) :=
  if_neg (not_le.mpr (by positivity : 0 < 8*t^2))

theorem square_faint (ht : 0 < t) : faint t ^2 = q (t^2) := by
  rw [faint_exp ht,sq,← exp_add,Echo.q_exp (by positivity)]
  congr 1
  field_simp
  ring

theorem damp_eq (ht : 0 < t) : damp t = faint t * (t^2)⁻¹ := by
  unfold damp faint
  rw [(glue_deriv _).deriv]
  field_simp
  norm_num

theorem small_eq (hu : 98 ≤ u) (ht : 0 ≤ t) (hh : t^2 ≤ 1/128) :
    bank u (stitch u t) = smallHeight u t := by
  rcases ht.eq_or_lt with rfl|hp
  · rw [stitch_start,origin]
    simp [smallHeight,faint]
  have hx : |(stitch u t).1| ≤ 8/5 := by linarith [stitch_size u hh]
  have he := stitch_offset hu hp hh
  have hg (z : ℝ) : S z = expNegInvGlue z * den z := by
    rw [smoothTransition,div_eq_mul_inv,den]
  change bank u ((stitch u t).1,t^2) = _
  rw [bank,right_side _ _ (sq_nonneg t),taper_full hx,one_mul,
    ground_right (sq_nonneg t),RootRidge.row,he,extra,smoothTransition.zero_of_nonpos
      (by linarith : t^2-1 ≤ 0),hg,hg,hg,(Echo.q_powers (sq_pos_of_pos hp)).1,
      (Echo.q_powers (sq_pos_of_pos hp)).2,smallHeight,square_faint hp]
  unfold smoothPart clockBox Echo.crest base q
  simp only
  ring

theorem box_rate (u : ℝ) (ht : 0 < t) :
    HasDerivAt (clockBox u) ((t^2)⁻¹ • rapid (clockBox u t,cos t⁻¹)) t := by
  convert ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (gain u))).prodMk
    (hasDerivAt_inv ht.ne').sin using 1
  ext <;> simp [rapid,clockBox] <;> field_simp

theorem small_rate (u : ℝ) (ht : 0 < t) :
    HasDerivAt (smallHeight u) (faint t * factorRate (clockBox u t,cos t⁻¹)) t := by
  have hf := ((part_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (box_rate u ht))
  rw [map_smul,smul_eq_mul] at hf
  convert ((((faint_smooth.differentiable (by simp) t).hasDerivAt.fun_pow 2).fun_mul
    hf).const_add 400) using 1
  simp only [factorRate,smoothRate,Function.comp_apply,clockBox,damp_eq ht]
  ring


theorem speed_compact : ∃ C ≥ (0:ℝ), ∀ u : ℝ, ∀ t ∈ Icc (0:ℝ) 1,
    |factorRate (clockBox u t,cos t⁻¹)| ≤ C := by
  have hs : Continuous smoothRate := by
    have h := part_smooth.continuous_fderiv (by simp)
    exact (h.comp continuous_fst).clm_apply (show Continuous rapid by unfold rapid;fun_prop)
  have hg := (expNegInvGlue.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hf := faint_smooth.continuous_deriv (by simp)
  have hp := part_smooth.continuous
  have hc : Continuous factorRate := by unfold factorRate damp;fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Box × ℝ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 C,le_max_left ..,fun u t ht => ?_⟩
  have hb : (clockBox u t,cos t⁻¹) ∈ closedBall (0:Box × ℝ) 1 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,clockBox,Prod.norm_def,Prod.norm_def]
    exact max_le (max_le (max_le ((abs_of_nonneg ht.1).trans_le ht.2)
        ((abs_of_nonneg (gain_bound u).1).trans_le (gain_bound u).2))
      (abs_sin_le_one _)) (abs_cos_le_one _)
  exact (hC _ hb).trans (le_max_right ..)

end Water.Fare
