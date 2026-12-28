import Grooves.Sharp

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

namespace Sharp

theorem square_margin {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) (u : ℝ) :
    t/8 < u^2+(1-5*t*u/4)^2-(1-t*(1-u))^2 := by
  have hp : 23/8 ≤ 32-97*t+90*t^2-25*t^3 := by
    have h0 : 0 ≤ 1/2-t := by linarith
    linarith [sq_nonneg (1/2-t),pow_nonneg h0 3]
  have hsq : t^2 ≤ 1/4 := by nlinarith
  have hs : t/8*(16+9*t^2) < t*(32-97*t+90*t^2-25*t^3) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num : (0:ℝ)<8),mul_assoc t]
    apply (mul_lt_mul_iff_right₀ ht).mpr
    linarith
  apply (mul_lt_mul_iff_left₀ (show 0 < 16+9*t^2 by positivity)).mp
  calc
    _ < t*(32-97*t+90*t^2-25*t^3) := hs
    _ ≤ _ := by
      linarith [sq_nonneg ((16+9*t^2)*u-36*t+16*t^2)]

theorem normal_clearance {X y t : ℝ} (hx : X ∈ Icc (0:ℝ) 1)
    (ht : 0 < t) (hu : t ≤ 1/2) (hy : |y| ≤ 5*t*(1-X)/4+t/320) :
    (1-t*X)^2 < (1-X)^2 + (1-|y|)^2 := by
  have ht' := mul_nonneg ht.le hx.1
  have h0 : 0 ≤ 1-5*t*(1-X)/4-t/320 := by linarith
  have h1 : 0 ≤ 5*t*(1-X) := mul_nonneg (by positivity) (sub_nonneg.mpr hx.2)
  have he := pow_le_pow_left₀ h0 (show 1-5*t*(1-X)/4-t/320 ≤ 1-|y| by linarith) 2
  have h := square_margin ht hu (1-X)
  rw [sub_sub_cancel] at h
  linarith [sq_nonneg t,mul_nonneg ht.le h1]

/-- A band at sufficient height clears either unit-radius dome. The estimate
    is uniform down to the limiting slope of 800 metres per kilometre. -/
theorem clearance {L c x y V : ℝ} (hL : 800 < L) (hc : 400 ≤ c)
    (hx : |x| ≤ 1) (hd : c*|x| ≤ V) (hy : |y| ≤ (401-V)/(0.8*L))
    {u v : ℝ} (hu : |u| = 1) (hv : |v| = 1) :
    L*(1-√((x-u)^2+(y-v)^2)) < c*|x| := by
  have hl : 0 < L := by linarith
  have ht : 0 < 400/L := by positivity
  have hk : 400/L ≤ 1/2 := by rw [div_le_iff₀ hl];linarith
  have hi := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
  have hz : |y| ≤ 5*(400/L)*(1-|x|)/4 + (400/L)/320 := by
    apply hy.trans
    field_simp
    linarith
  have hs := normal_clearance ⟨abs_nonneg x,hx⟩ ht hk hz
  have ha {s w : ℝ} (hw : |w| = 1) : (1-|s|)^2 ≤ (s-w)^2 := by
    have h := abs_abs_sub_abs_le_abs_sub s w
    rw [hw,abs_sub_comm |s|] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h1 := hs.trans_le (add_le_add (ha (s:=x) hu) (ha (s:=y) hv))
  have he : 1-400/L*|x| < √((x-u)^2+(y-v)^2) := Real.lt_sqrt_of_sq_lt h1
  have he' := mul_lt_mul_of_pos_left he hl
  rw [mul_sub,← mul_assoc L,mul_div_cancel₀ _ hl.ne'] at he'
  linarith

end Sharp
end Grooves
