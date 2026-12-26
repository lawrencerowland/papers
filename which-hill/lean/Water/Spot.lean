import Water.Pin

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


open SixCases
/-! Compare the signal at the marked point with the maximum
difference in metres over the whole square. -/

def differences (u v : ℝ) :=
  (fun p => |landscape u p-landscape v p|) '' frame
def vertical (u v : ℝ) := sSup (differences u v)

theorem attained (u v : ℝ) : IsGreatest (differences u v) (vertical u v) := by
  have hc : IsCompact (differences u v) := frame_compact.image
    ((peaks u).1.smooth.continuous.sub (peaks v).1.smooth.continuous).abs
  exact hc.isGreatest_sSup (Nonempty.image _ ⟨pin,pin_in⟩)

theorem pin_le (u v : ℝ) : |landscape u pin-landscape v pin| ≤ vertical u v :=
  (attained u v).2 ⟨pin,pin_in,rfl⟩

theorem delta_centre (hu : 98 ≤ u) (hv : 98 ≤ v) (y : ℝ) :
    |centre u y-centre v y| ≤ |gain u-gain v| := by
  have he : centre u y-centre v y =
      (1-S (128*y-1)) * ((gain u-gain v)*sin (RootRidge.phase y)) / 16 := by
    unfold centre wave
    rw [bonus_off hu,bonus_off hv]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16),abs_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
  have hi := mul_le_of_le_one_right (abs_nonneg (gain u-gain v)) (abs_sin_le_one (RootRidge.phase y))
  have hk := mul_le_of_le_one_left (mul_nonneg (abs_nonneg (gain u-gain v))
    (abs_nonneg (sin (RootRidge.phase y)))) (sub_le_self 1 (smoothTransition.nonneg (128*y-1)))
  linarith [abs_nonneg (gain u-gain v)]

theorem profile_lip :
    ∃ C > (0:ℝ), ∀ x ∈ Icc (-3:ℝ) 3, ∀ y ∈ Icc (-3:ℝ) 3, |bump x-bump y| ≤ C*|x-y| := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(-3:ℝ)) (b:=3)).exists_bound_of_continuousOn
    (Echo.bump_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 K,by positivity,fun x hx y hy => ?_⟩
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (f := bump)
    (fun t _ => Echo.bump_smooth.differentiable (by simp) t)
    (fun t h => (hK t h).trans (le_max_right 1 K)) hy hx

theorem upper_raw :
    ∃ C > (0:ℝ), ∀ u ≥ (98:ℝ), ∀ v ≥ (98:ℝ), ∀ p ∈ frame,
      |bank u p-bank v p| ≤ C * |gain u-gain v| := by
  obtain ⟨K,hK,hl⟩ := profile_lip
  have hc : Continuous (fun p : Plane => taper p.1 * extra p.2) := by
    unfold taper extra;fun_prop
  obtain ⟨L,hL⟩ := frame_compact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 L * K,by positivity,?_⟩
  rintro u hu v hv ⟨x,y⟩ h
  have ha (s : ℝ) : x-centre s y ∈ Icc (-3:ℝ) 3 := by
    have he : |centre s y| ≤ 1 := by rw [← RootRidge.row];exact east_bdd _ _
    have hx : x ∈ strip := (show (x,y) ∈ strip ×ˢ strip by rwa [square_eq]).1
    constructor <;> linarith [abs_le.mp he,hx.1,hx.2]
  have hh := hl _ (ha u) _ (ha v)
  rw [sub_sub_sub_cancel_left,abs_sub_comm (centre v y)] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left (delta_centre hu hv y) hK.le)
  rw [RootRidge.formula,RootRidge.formula]
  simp only
  rw [← mul_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_assoc,abs_mul,mul_assoc]
  exact mul_le_mul ((hL (x,y) h).trans (le_max_right ..)) hb (abs_nonneg _) (by positivity)

theorem upper_vertical :
    ∃ C > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ v ∈ Icc (98:ℝ) 99,
      vertical u v ≤ C * |gain u-gain v| := by
  obtain ⟨C,hC,h⟩ := upper_raw
  refine ⟨C,hC,fun u hu v hv => ?_⟩
  obtain ⟨p,hp,he⟩ := (attained u v).1
  change |landscape u p-landscape v p| = _ at he
  rw [← he,left hu.2,left hv.2]
  exact h _ hu.1 _ hv.1 _ (flatten.into hp)


theorem lower_vertical :
    ∃ c > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ v ∈ Icc (98:ℝ) 99,
      c * |gain u-gain v| ≤ |landscape u pin-landscape v pin| := by
  obtain ⟨c,hc,hm⟩ := measured
  refine ⟨c,hc,fun u hu v hv => ?_⟩
  rcases le_total u v with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (gain_strict.antitoneOn hu hv he)),
      abs_sub_comm]
    exact (hm u hu v hv he).trans (le_abs_self _)
  rw [abs_sub_comm (gain u),abs_of_nonneg (sub_nonneg.mpr (gain_strict.antitoneOn hv hu he))]
  exact (hm v hv u hu he).trans (le_abs_self _)

/-- One fixed interior spot controls the whole height map up to a
uniform constant *within this specified one-parameter model*. -/
theorem one_spot : pin ∈ frame ∧
    StrictMonoOn (fun u => landscape u pin) (Icc (98:ℝ) 99) ∧
    ∃ L > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ v ∈ Icc (98:ℝ) 99,
      |landscape u pin-landscape v pin| ≤ vertical u v ∧
      vertical u v ≤ L * |landscape u pin-landscape v pin| := by
  obtain ⟨c,hc,h⟩ := lower_vertical
  obtain ⟨C,hC,h'⟩ := upper_vertical
  refine ⟨pin_in,single_pin,C/c,by positivity,fun u hu v hv => ⟨pin_le u v,?_⟩⟩
  exact (h' _ hu _ hv).trans (by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left (h _ hu _ hv) hC.le])

end Water.Fare
