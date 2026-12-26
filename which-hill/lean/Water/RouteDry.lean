import Water.CommonRoute

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


open RootRidge (wiggle slide slide_in)
open scoped NNReal

theorem first_part (hu : 98 ≤ u) (hx : 0 < x) (hh : x^2 ≤ 1/128) :
    400 ≤ RootRidge.bank u (4*wiggle x,x^2) := by
  apply RootRidge.step_band ⟨by positivity,by linarith⟩
  rw [RootRidge.swing_near u hh,RootRidge.bonus_off hu,Fare.phase_t hx,wiggle]
  rw [show 4*(x^2*sin x⁻¹)-RootRidge.gain u*(1+0*√(x^2))*sin x⁻¹/16 =
    (4*x^2-RootRidge.gain u/16)*sin x⁻¹ by ring,abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
  have hb := RootRidge.gain_bound u
  rw [abs_le]
  constructor <;> linarith [hb.1,hb.2]

def spare := 1/16-Echo.radius 99.4

theorem spare_pos : 0 < spare := by
  have hh := (Thread.dial_lt (99.4)).mpr (by norm_num)
  unfold spare Echo.radius
  linarith

theorem second_part (hu : u ≤ 99.4) (hx : 0 < x) (hh : x^2 ≤ 1/128)
    (hs : 8*x^2 ≤ spare) : 400 ≤ Thread.bank u (4*wiggle x,x^2) := by
  apply Thread.step_band ⟨by positivity,by linarith⟩
  rw [Thread.centre_near _ hh]
  have hb : |Thread.wave u (x^2)/8| ≤ Echo.radius 99.4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    refine le_trans ?_ (Echo.radius_mono hu)
    exact div_le_div_of_nonneg_right (Thread.wave_bound ..) (by norm_num)
  have hw : |4*wiggle x| ≤ 4*x^2 := by
    rw [wiggle,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (sq_nonneg x)]
    linarith [mul_le_of_le_one_right (sq_nonneg x) (abs_sin_le_one x⁻¹)]
  unfold spare at hs
  exact (abs_sub ..).trans (by linarith)

theorem side_of_path (r x : ℝ) : (track r x).2 = slide x := rfl

theorem carried (A : RowLaw) (r x : ℝ) :
    A.terrain (actual r x) = A.bank (track r x) := by
  change A.bank (Fare.flatten.map (Fare.flatten.map.symm (track r x))) = _
  rw [Homeomorph.apply_symm_apply]

theorem slow_bank (r t x : ℝ) (hu : u ≤ 99) :
    narrow t u (actual r x) = RootRidge.bank (tune t u (slide x)) (track r x) := by
  rw [first_desc _ hu,carried];rfl

theorem fast_bank (r t x : ℝ) (hu : 99 ≤ u) :
    narrow t u (actual r x) = Thread.bank (tune t u (slide x)) (track r x) := by
  rw [second_desc _ hu,carried];rfl

theorem unchanged (r x : ℝ) (ht : 0 < t) (u : ℝ) (hx : 2*t ≤ slide x) :
    narrow t u (actual r x) = score r x := by
  rcases le_total u 99 with h|h
  · rw [slow_bank _ _ _ h,away ht hx]
    simp [RootRidge.bank,RootRidge.setting,RootRidge.wave,RootRidge.gain,score]
  · rw [fast_bank _ _ _ h,away ht hx]
    simp [Thread.bank,Thread.setting,Thread.wave,Thread.gain,score]

theorem other_bank (r t u : ℝ) (hx : x ≤ 0) : narrow t u (actual r x) = score r x := by
  have hy : slide x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)
  rcases le_total u 99 with h|h
  · rw [slow_bank _ _ _ h,score,Start.first hx,quiet_left hy,RootRidge.bank,west_top _ hy,west_top _ hy]
  · rw [fast_bank _ _ _ h,score,Start.first hx,quiet_left hy,Thread.bank,west_top _ hy,west_top _ hy]

namespace Start

variable (hr : Start r)
include hr

theorem stays (ht : 0 < t) (hc : 2*t ≤ r^2) (he : 16*t ≤ spare)
    (hu : u ∈ Icc (98:ℝ) 99.4) (hx : x ∈ times) : 400 ≤ narrow t u (actual r x) := by
  rcases le_or_gt x 0 with h|h
  · rw [other_bank _ _ _ h]
    exact hr.dry hx
  rcases le_or_gt (2*t) (slide x) with hy|hy
  · rw [unchanged _ _ ht _ hy]
    exact hr.dry hx
  rw [slide,abs_of_pos h,← sq] at hy
  have hh := (hy.le.trans hc).trans hr.tiny
  have hs : x ∈ Icc 0 r := ⟨h.le,by nlinarith [hr.range.1]⟩
  rcases le_total u 99 with h'|h'
  · rw [slow_bank _ _ _ h',hr.middle hs]
    apply first_part _ h hh
    unfold tune
    linarith [hu.1,mul_le_mul_of_nonpos_left (smoothTransition.le_one (2-slide x/t))
      (sub_nonpos.mpr h')]
  · rw [fast_bank _ _ _ h',hr.middle hs]
    apply second_part _ h hh (by linarith)
    unfold tune
    linarith [hu.2,mul_le_mul_of_nonneg_left (smoothTransition.le_one (2-slide x/t))
      (sub_nonneg.mpr h')]

end Start
end Water.Track
