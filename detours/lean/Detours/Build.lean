import Detours.Glue

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last
local notation "S" => Real.smoothTransition
local notation "E" => expNegInvGlue

def denom (t : ℝ) := E t + E (1-t)
def gain (y : ℝ) :=
  400 * (E (4*y))^7 / denom (y/2) +
    300 / denom (4*y) + 100 * (E (4*y))^3 / denom y -
    800 * S (y-1) / denom (4*y)

theorem gain_smooth : ContDiff ℝ ∞ gain := by
  have hz (r : ℝ) : denom r ≠ 0 := (smoothTransition.pos_denom r).ne'
  have hd : ContDiff ℝ ∞ denom := by unfold denom;fun_prop
  unfold gain
  fun_prop (disch := intro r;exact hz _)

theorem power_glue (v : ℝ) (n : ℕ) (hn : 0 < n) :
    E (v/n) = (E v)^n := by
  rcases le_or_gt v 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (by positivity)),
        expNegInvGlue.zero_of_nonpos h,zero_pow hn.ne']
  simp only [expNegInvGlue, if_neg h.not_ge,
    if_neg (show 0 < v/(n:ℝ) by positivity).not_ge, ← Real.exp_nat_mul,inv_div]
  congr 1
  ring

theorem extract (y : ℝ) : extra y = E (4*y) * gain y := by
  have h₁ : E (y/2) = (E (4*y))^8 := by
    convert power_glue (4*y) 8 (by norm_num) using 2
    push_cast;ring
  have h₂ : E y = (E (4*y))^4 := by
    convert power_glue (4*y) 4 (by norm_num) using 2
    push_cast;ring
  have h₃ : S (y-1) = S (y-1) * S (4*y) := by
    rcases le_or_gt y 1 with h|h
    · rw [smoothTransition.zero_of_nonpos (by linarith : y-1 ≤ 0),zero_mul]
    rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*y),mul_one]
  have eq (r : ℝ) : S r = E r / denom r := rfl
  rw [extra,gain]
  conv_lhs => rw [h₃]
  rw [eq (y/2), eq (4*y),eq y,h₁,h₂]
  ring

def mask (t : ℝ) := S (16*t-2) * S (14-16*t)

theorem mask_law (t : ℝ) : mask t = 1 ∨ curve t = 0 := by
  by_cases ht : t ∈ Icc (3/16:ℝ) (13/16)
  · left
    rw [mask,smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ 16*t-2),
      smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ 14-16*t),one_mul]
  right
  rcases not_and_or.mp (show ¬ (3/16 ≤ t ∧ t ≤ 13/16) from ht) with h|h
  · rw [curve,smoothTransition.zero_of_nonpos (by linarith : 16*t-3 ≤ 0),mul_zero,zero_mul]
  rw [curve,smoothTransition.zero_of_nonpos (by linarith : 13-16*t ≤ 0),mul_zero]

theorem mask_out {t : ℝ} (h : t ∉ active) : mask t = 0 := by
  rcases not_and_or.mp (show ¬ (1/8 ≤ t ∧ t ≤ 7/8) from h) with h|h
  · rw [mask,smoothTransition.zero_of_nonpos (by linarith : 16*t-2 ≤ 0),zero_mul]
  rw [mask,smoothTransition.zero_of_nonpos (by linarith : 14-16*t ≤ 0),mul_zero]

def changed (x y b : ℝ) :=
  bump (x - (S (2*y-1)+(1-S (128*y-1))*b/8)) - bump (x - S (2*y-1))

def detail (z : Jet) := mask z.2.1 * changed z.1.1 (z.1.2/4) z.2.2.1

theorem detail_smooth : ContDiff ℝ ∞ detail := by
  unfold detail mask changed bump
  fun_prop

theorem detail_off : quiet detail := by
  intro z hz
  rw [detail,mask_out hz,zero_mul]

theorem ridge_part (a : ℕ → ℝ) (x y : ℝ) :
    detail (lift a (x,4*y)) =
      bump (x-east (dial a y) y) - bump (x-east 0 y) := by
  have hc : east (dial a y) y =
      S (2*y-1)+(1-S (128*y-1))*sin (angle a (4*y))/8 := by
    by_cases h : y = 0
    · subst y
      norm_num [east,dial,angle,offset,cell,curve,smoothTransition.zero_of_nonpos]
    exact east_dial a h
  have hz : east 0 y = S (2*y-1) := by simp [east]
  simp only [detail,lift,hc,hz,mul_div_cancel_left₀ y (by norm_num : (4:ℝ) ≠ 0)]
  rcases mask_law (offset (4*y)) with h|h
  · rw [h,one_mul]
    rfl
  simp [angle,h,changed]

theorem built {a : ℕ → ℝ} (ha : Slow a) : Works (dial a) := by
  refine ⟨?_,fun _ hy => moving a hy⟩
  let r (p : Plane) := (p.1,4*p.2)
  have hr : ContDiff ℝ ∞ r := by unfold r;fun_prop
  have hg : ContDiff ℝ ∞ (fun p : Plane => taper p.1 * gain p.2) :=
    (show ContDiff ℝ ∞ (fun p : Plane => taper p.1) by unfold taper;fun_prop).mul
      (gain_smooth.comp contDiff_snd)
  have hs := (Last.smooth 0).add (hg.mul ((damped ha detail_smooth detail_off).comp hr))
  convert hs using 1
  ext p
  simp only [Function.comp_apply, r,smul_eq_mul,ridge_part,base,raw,extract]
  ring

end Waves
end Detours
