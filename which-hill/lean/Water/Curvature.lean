import Water.Splice

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! Logarithmic concavity of the smooth step. Work with its
logarithmic derivative on the open interval, avoiding 0/0 at an edge. -/

def pair (t : ℝ) := t⁻¹^2 + (1-t)⁻¹^2
def change (t : ℝ) := (1-S t)*pair t
def numerator (t : ℝ) := S t*pair t^2 + 2*t⁻¹^3 - 2*(1-t)⁻¹^3

theorem derivative_step (t : ℝ) : HasDerivAt S (S t*change t) t := by
  have hv := (glue_deriv (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  have hh := (glue_deriv t).div ((glue_deriv t).add hv) (smoothTransition.pos_denom t).ne'
  convert hh using 1
  simp only [smoothTransition,change,pair,Pi.add_apply,Function.comp_apply]
  have hd := smoothTransition.pos_denom t
  field_simp
  ring

theorem polynomial (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ 1-3*z+2*z^2+2*z^3+5*z^4+z^5 := by
  have hp := hz.1
  have h₄ := pow_nonneg hp 4
  have h₅ := pow_nonneg hp 5
  rcases le_total z (1/2) with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz.2)
      (show 0 ≤ 1-2*z by linarith),pow_nonneg hp 3]
  nlinarith [sq_nonneg (z-3/4),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 3]

theorem numerator_nonneg (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ numerator t := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  unfold numerator
  rcases le_total t (1/2) with h|h
  · have hv : (1-t)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ hq hp).mpr (by linarith)
    linarith [pow_le_pow_left₀ (inv_pos.mpr hq).le hv 3,
      mul_nonneg (smoothTransition.nonneg t) (sq_nonneg (pair t))]
  have hS : 1/2 ≤ S t := step_half.symm.trans_le (smoothTransition.monotone h)
  have hz : (1-t)/t ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (by linarith)⟩
  have he : 0 ≤ 1/2*pair t^2 + 2*t⁻¹^3 - 2*(1-t)⁻¹^3 := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 2 * (1-t)^4 / t by positivity)
    convert polynomial hz using 1
    unfold pair
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_right hS (sq_nonneg (pair t))]

theorem derivative_pair (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt pair (2*(1-t)⁻¹^3-2*t⁻¹^3) t := by
  have ha := ((hasDerivAt_id' t).fun_inv ht.1.ne').fun_pow 2
  have hb := (((hasDerivAt_id' t).const_sub 1).fun_inv (sub_pos.mpr ht.2).ne').fun_pow 2
  convert ha.fun_add hb using 1
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  norm_num
  field_simp
  ring

theorem derivative_change (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt change (-(1-S t)*numerator t) t := by
  convert ((derivative_step t).const_sub 1).fun_mul (derivative_pair ht) using 1
  unfold numerator change
  ring

theorem change_anti : AntitoneOn change (Ioo 0 1) := by
  have hd : DifferentiableOn ℝ change (Ioo 0 1) :=
    fun _ h => (derivative_change h).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hd.continuousOn (hd.mono interior_subset)
  intro y hy
  have h : y ∈ Ioo (0:ℝ) 1 := interior_subset hy
  rw [(derivative_change h).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr (smoothTransition.le_one _))) (numerator_nonneg h)


def logSlope (x : ℝ) := 512*x * change (1-256*x^2)

theorem logSlope_nn (hx : 0 ≤ x) : 0 ≤ logSlope x := by
  have hc (z : ℝ) : 0 ≤ change z := mul_nonneg
    (sub_nonneg.mpr (smoothTransition.le_one _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_nonneg (by positivity) (hc _)

theorem logSlope_neg (x : ℝ) : logSlope (-x) = -logSlope x := by
  rw [logSlope,logSlope,neg_sq];ring

theorem logSlope_abs (x : ℝ) : |logSlope x| = logSlope |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (logSlope_nn h)]
  rw [abs_of_nonpos h,logSlope_neg]
  exact abs_of_nonpos (by linarith [logSlope_nn (neg_nonneg.mpr h),logSlope_neg x])

theorem logSlope_mono (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1/16) :
    logSlope x ≤ logSlope y := by
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx,show logSlope 0 = 0 by simp [logSlope]]
    exact logSlope_nn (hx.trans_le h)
  have hh {s : ℝ} (hp : 0 < s) (ht : s < 1/16) :
      1-256*s^2 ∈ Ioo (0:ℝ) 1 :=
    ⟨by nlinarith [pow_lt_pow_left₀ ht hp.le (by decide : 2 ≠ 0)],by nlinarith⟩
  have ha := change_anti (hh (hx.trans_le h) hy) (hh hx (h.trans_lt hy))
    (by nlinarith)
  have hb : 0 ≤ change (1-256*x^2) := mul_nonneg
    (sub_nonneg.mpr (smoothTransition.le_one _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_le_mul (by linarith : 512*x ≤ 512*y) ha hb (by linarith)

theorem derivative_bump (x : ℝ) :
    HasDerivAt bump (-(bump x)*logSlope x) x := by
  have hd := (((hasDerivAt_id' x).fun_pow 2).const_mul 256).const_sub 1
  convert (derivative_step _).comp x hd using 1
  simp [bump,logSlope]
  ring

theorem shifted (hc : |c|+radius u < 1/16) (t : ℝ) :
    |c-radius u*sin t| < 1/16 := by
  refine lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt (add_le_add (le_refl _) ?_) hc)
  rw [abs_mul,abs_of_nonneg (radius_box u).1]
  exact mul_le_of_le_one_right (radius_box _).1 (abs_sin_le_one _)

end Water.Echo
