import Paired.Shift
/-! The equal-shift identity is an exact statement for all Borel sets.
It does not rely on invertibility of the height profile. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff ENNReal
namespace Paired.Slide
variable {t u y r M : ℝ}

def radius (t y : ℝ) := |undo t y - 1|
def survey (t : ℝ) := (volume.restrict (Icc (left t) (right t))).map (radius t)

theorem radius_cont (ht : Good t) : Continuous (radius t) :=
  ((undo_smooth ht).continuous.sub continuous_const).abs

theorem width (ht : Good t) (r : ℝ) :
    survey t (Iic r) = ENNReal.ofReal (2*min r (3/4)) := by
  rw [survey,Measure.map_apply (radius_cont ht).measurable measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Icc]
  let d := min r (3/4)
  have he : radius t ⁻¹' Iic r ∩ Icc (left t) (right t) =
      Icc (shift t (1-d)) (shift t (1+d)) := by
    ext y
    have hm := undo_mono ht
    have ha : y ∈ Icc (left t) (right t) ↔ |undo t y-1| ≤ 3/4 := by
      rw [mem_Icc,← hm.le_iff_le (a := left t) (b := y),← hm.le_iff_le (a := y) (b := right t),
        left_eq ht,right_eq ht,abs_le]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    rw [mem_inter_iff,mem_preimage,mem_Iic,ha,radius,← le_min_iff,abs_le,mem_Icc,
      ← hm.le_iff_le (a := shift t _) (b := y),← hm.le_iff_le (a := y) (b := shift t _),
      inv ht,inv ht]
    unfold d
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have hd : D (1-d) = D (1+d) := by unfold D;congr 1;ring
  rw [he,Real.volume_Icc,shift,shift,hd]
  unfold d
  congr 1
  ring

theorem same_survey (ht : Good t) (hu : Good u) : survey t = survey u := by
  haveI : IsFiniteMeasure (survey t) := by unfold survey;infer_instance
  exact Measure.ext_of_Iic _ _ (fun r => (width ht r).trans (width hu r).symm)

theorem survey_mass (ht : Good t) (hu : Good u) {F : ℝ → ℝ}
    (hF : Continuous F) {B : Set ℝ} (hB : MeasurableSet B) :
    mass (F ∘ radius t) B (left t) (right t) =
      mass (F ∘ radius u) B (left u) (right u) := by
  have he {a : ℝ} (ha : Good a) :
      mass (F ∘ radius a) B (left a) (right a) = survey a (F ⁻¹' B) := by
    rw [survey,Measure.map_apply (radius_cont ha).measurable (hF.measurable hB),
      Measure.restrict_apply' measurableSet_Icc,inter_comm]
    rfl
  rw [he ht,he hu,same_survey ht hu]

def hilltop (M r : ℝ) := M + (800-M)*smoothTransition (1-16/9*r^2)
def summit (M t y : ℝ) := hilltop M (undo t y - 1)

theorem hilltop_even (M r : ℝ) : hilltop M |r| = hilltop M r := by simp [hilltop,sq_abs]
theorem hilltop_smooth (M : ℝ) : ContDiff ℝ ∞ (hilltop M) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold hilltop
  fun_prop

theorem smooth (M : ℝ) (ht : Good t) : ContDiff ℝ ∞ (summit M t) :=
  (hilltop_smooth M).comp ((undo_smooth ht).sub contDiff_const)

theorem ground_level (M : ℝ) (hr : 3/4 ≤ |r|) : hilltop M r = M := by
  have he : 1-16/9*r^2 ≤ 0 := by nlinarith [sq_abs r]
  simp [hilltop,smoothTransition.zero_of_nonpos he]

theorem before (M : ℝ) (ht : Good t) (hy : y ≤ left t) : summit M t y = M := by
  have hh := (undo_mono ht).monotone hy
  rw [left_eq ht] at hh
  exact ground_level M (by linarith [neg_le_abs (undo t y-1)])

theorem after (M : ℝ) (ht : Good t) (hy : right t ≤ y) : summit M t y = M := by
  have hh := (undo_mono ht).monotone hy
  rw [right_eq ht] at hh
  exact ground_level M (by linarith [le_abs_self (undo t y-1)])

theorem peak (M : ℝ) (ht : Good t) : summit M t 1 = 800 := by
  simp [summit,hilltop,top_eq ht]

theorem summit_in (ht : Good t) (hy : y ∈ Icc (left t) (right t)) :
    1-16/9*(undo t y-1)^2 ∈ Icc (0:ℝ) 1 := by
  have ha := (undo_mono ht).monotone hy.1
  have hb := (undo_mono ht).monotone hy.2
  rw [left_eq ht] at ha
  rw [right_eq ht] at hb
  constructor <;> nlinarith [sq_nonneg (undo t y-1)]

theorem rises (ht : Good t) (hm : M < 800) (hh : 1 ≤ right t) :
    StrictMonoOn (summit M t) (Icc (left t) 1) := by
  intro y hy z hz h
  unfold summit hilltop
  have ha := (undo_mono ht).monotone hz.2
  rw [top_eq ht] at ha
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (step_strict (summit_in ht ⟨hy.1,hy.2.trans hh⟩)
      (summit_in ht ⟨hz.1,hz.2.trans hh⟩) (by nlinarith [undo_mono ht h])) (by linarith)) _

theorem falls (ht : Good t) (hm : M < 800) (hh : left t ≤ 1) :
    StrictAntiOn (summit M t) (Icc 1 (right t)) := by
  intro y hy z hz h
  unfold summit hilltop
  have ha := (undo_mono ht).monotone hy.1
  rw [top_eq ht] at ha
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (step_strict (summit_in ht ⟨hh.trans hz.1,hz.2⟩)
      (summit_in ht ⟨hh.trans hy.1,hy.2⟩) (by nlinarith [undo_mono ht h])) (by linarith)) _

theorem summit_speed (ht : Good t) (hm : M < 800)
    (hy : y ∈ Ioo (left t) (right t)) (hn : y ≠ 1) :
    deriv (summit M t) y ≠ 0 := by
  have h₁ := undo_mono ht hy.1
  have h₂ := undo_mono ht hy.2
  rw [left_eq ht] at h₁
  rw [right_eq ht] at h₂
  have hp : undo t y-1 ≠ 0 := sub_ne_zero.mpr (fun h => hn ((undo_mono ht).injective
    (h.trans (top_eq ht).symm)))
  obtain ⟨b,hb,he⟩ := step_deriv_pos (u := 1-16/9*(undo t y-1)^2)
    ⟨by nlinarith,by nlinarith [sq_pos_of_ne_zero hp]⟩
  have ha := (((undo_smooth ht).differentiable (by simp) y).hasDerivAt.sub_const 1).pow 2
  have hd := ((he.comp y ((ha.const_mul (16/9)).const_sub 1)).const_mul (800-M)).const_add M
  apply mt (fun hh => hd.deriv.symm.trans (show deriv (summit M t) y = 0 from hh))
  have hu := (undo_pos ht y).ne'
  have hv : 800-M ≠ 0 := by linarith
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact mul_ne_zero hv (mul_ne_zero hb.ne' (neg_ne_zero.mpr (mul_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero (by norm_num) hp) hu))))

end Paired.Slide
