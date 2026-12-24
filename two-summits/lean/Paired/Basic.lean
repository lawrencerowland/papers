import TwoSummits
import Mathlib.Order.Monotone.Union

/-! A smooth pair on the same square as TwoSummits. Here horizontal units are
kilometres, and heights are in metres. The Boolean argument is 'deep'. -/
noncomputable section
open Set Real TwoSummits
open scoped ContDiff

namespace Paired

def ramp (a b y : ℝ) := smoothTransition ((y-a)/(b-a))
def segment (a b l h y : ℝ) := l + (h-l) * ramp a b y
def taper (x : ℝ) := smoothTransition ((25/36)*(4-x^2))

/-- Horizontal location of the highest point in a row at depth y. -/
def spine (y : ℝ) :=
  -ramp (-2) (-1) y + ramp (-1) (-1/4) y +
    ramp (1/4) 1 y - ramp 1 (5/4) y

/-- Loss of height on the inner strip, with value zero outside. -/
def middleLoss (deep : Bool) (y : ℝ) := if deep then
    10*ramp (-1/4) (-1/8) y + 350*ramp (-1/8) 0 y -
    350*ramp 0 (1/8) y - 10*ramp (1/8) (1/4) y
  else 10*ramp (-1/4) 0 y - 10*ramp 0 (1/4) y

/-- Total loss is always 360 m on the far strip. The junction moves. -/
def rearLoss (deep : Bool) (y : ℝ) := if deep then
    10*ramp (5/4) (13/8) y + 350*ramp (13/8) (15/8) y
  else 10*ramp (5/4) (11/8) y + 350*ramp (11/8) (15/8) y

/-- Row maximum. The heights at the two summits are both 800 m. -/
def row (deep : Bool) (y : ℝ) :=
  800*ramp (-2) (-1) y - 80*ramp (-1) (-1/4) y - middleLoss deep y +
  80*ramp (1/4) 1 y - 80*ramp 1 (5/4) y - rearLoss deep y -
  360*ramp (15/8) 2 y

def colHeight (x p h : ℝ) := taper x * (h * (1-(x-p)^2/80))
def height (deep : Bool) (x y : ℝ) := colHeight x (spine y) (row deep y)
def profile (x : ℝ) := taper x * (800-10*(|x|-1)^2)
def saddle (deep : Bool) : ℝ := if deep then 360 else 710

variable {a b l h x y : ℝ}

theorem before (hab : a < b) (hy : y ≤ a) : ramp a b y = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hy) (sub_nonneg.mpr hab.le))

theorem after (hab : a < b) (hy : b ≤ y) : ramp a b y = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith))

theorem step_flip (t : ℝ) : smoothTransition (1-t) = 1 - smoothTransition t := by
  have hn := (smoothTransition.pos_denom t).ne'
  unfold smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1-t)), eq_sub_iff_add_eq, ← add_div]
  rw [add_comm (expNegInvGlue (1-t)), div_self hn]

theorem glue_strict (hx : 0 ≤ x) (hy : x < y) : expNegInvGlue x < expNegInvGlue y := by
  rcases hx.eq_or_lt with hz|hp
  · rw [← hz, expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos (hx.trans_lt hy)
  have h := hp.trans hy
  simp only [expNegInvGlue, if_neg hp.not_ge, if_neg h.not_ge]
  exact Real.exp_lt_exp.mpr (neg_lt_neg ((inv_lt_inv₀ h hp).mpr hy))

theorem step_strict : StrictMonoOn smoothTransition (Icc 0 1) := by
  intro x hx y hy hxy
  have ha := glue_strict hx.1 hxy
  have hb := expNegInvGlue.monotone (sub_le_sub_left hxy.le 1)
  have hp := expNegInvGlue.pos_of_pos (show 0 < 1-x by linarith [hy.2])
  unfold smoothTransition
  rw [div_lt_div_iff₀ (smoothTransition.pos_denom x) (smoothTransition.pos_denom y)]
  have hh := (mul_le_mul_of_nonneg_left hb (expNegInvGlue.nonneg x)).trans_lt
    (mul_lt_mul_of_pos_right ha hp)
  linarith

theorem ramp_strict (hab : a < b) : StrictMonoOn (ramp a b) (Icc a b) := by
  have hd := sub_pos.mpr hab
  have hm (t : ℝ) (ht : t ∈ Icc a b) : (t-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_iff₀ hd).mpr (by linarith [ht.2])⟩
  intro x hx y hy hxy
  exact step_strict (hm x hx) (hm y hy) (div_lt_div_of_pos_right (by linarith) hd)

theorem segment_up (hab : a < b) (hlh : l < h) :
    StrictMonoOn (segment a b l h) (Icc a b) := by
  intro x hx y hy hxy
  exact add_lt_add_left (mul_lt_mul_of_pos_left (ramp_strict hab hx hy hxy)
    (sub_pos.mpr hlh)) _

theorem segment_down (hab : a < b) (hlh : h < l) :
    StrictAntiOn (segment a b l h) (Icc a b) := by
  intro x hx y hy hxy
  exact add_lt_add_left (mul_lt_mul_of_neg_left (ramp_strict hab hx hy hxy)
    (sub_neg.mpr hlh)) _

theorem mono_join {f : ℝ → ℝ} {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (h₁ : StrictMonoOn f (Icc u v)) (h₂ : StrictMonoOn f (Icc v w)) :
    StrictMonoOn f (Icc u w) := by
  rw [← Icc_union_Icc_eq_Icc hu hv]
  exact h₁.union h₂ (isGreatest_Icc hu) (isLeast_Icc hv)

theorem anti_join {f : ℝ → ℝ} {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (h₁ : StrictAntiOn f (Icc u v)) (h₂ : StrictAntiOn f (Icc v w)) :
    StrictAntiOn f (Icc u w) := by
  rw [← Icc_union_Icc_eq_Icc hu hv]
  exact h₁.union h₂ (isGreatest_Icc hu) (isLeast_Icc hv)

@[fun_prop] theorem ramp_smooth (a b : ℝ) : ContDiff ℝ ∞ (ramp a b) := by
  unfold ramp
  exact smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun y : ℝ => (y-a)/(b-a)) by fun_prop)

@[fun_prop] theorem spine_smooth : ContDiff ℝ ∞ spine := by
  unfold spine
  fun_prop

@[fun_prop] theorem row_smooth (deep : Bool) : ContDiff ℝ ∞ (row deep) := by
  unfold row
  cases deep <;> simp only [middleLoss,rearLoss,Bool.false_eq_true,if_false,if_true]
  all_goals fun_prop

@[fun_prop] theorem taper_smooth : ContDiff ℝ ∞ taper := by
  unfold taper
  exact smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => (25/36)*(4-x^2)) by fun_prop)

theorem smooth (deep : Bool) : ContDiff ℝ ∞ (Function.uncurry (height deep)) := by
  unfold Function.uncurry height colHeight
  fun_prop

theorem height_continuous (deep : Bool) (x : ℝ) : Continuous (height deep x) := by
  have hh := (smooth deep).continuous.comp
    ((continuous_const (y := x)).prodMk (show Continuous (id : ℝ → ℝ) from continuous_id))
  exact hh

end Paired
