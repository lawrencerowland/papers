import MountainPasses.Modulus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal

namespace MountainPasses

/-! One-dimensional estimates for §4. The even extension E of U has the continuous
odd derivative obtained from ω, capped outside [-1,1] to avoid any extension hypothesis. -/

def clip (t : ℝ) := min (max t 0) 1
def oddSlope (ω : ℝ → ℝ) (t : ℝ) := ω (clip t) - ω (clip (-t))
def evenU (ω : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, oddSlope ω u

theorem clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem clip_dist (t u : ℝ) : |clip t - clip u| ≤ |t-u| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (abs_max_sub_max_le_abs t u 0) ?_)
  simp

@[simp] theorem oddSlope_neg (ω : ℝ → ℝ) (t : ℝ) : oddSlope ω (-t) = -oddSlope ω t := by
  simp [oddSlope]

@[simp] theorem evenU_neg (ω : ℝ → ℝ) (t : ℝ) : evenU ω (-t) = evenU ω t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (oddSlope ω)
  simp only [oddSlope_neg,intervalIntegral.integral_neg,neg_zero] at h
  rw [evenU, intervalIntegral.integral_symm, ← h, neg_neg]
  rfl

@[simp] theorem evenU_zero (ω : ℝ → ℝ) : evenU ω 0 = 0 := by simp [evenU]

namespace Modulus
variable {ω : ℝ → ℝ} (h : Modulus ω) {a b d r t u : ℝ}
include h

theorem chord (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * ω b ≤ b * ω a := by
  rcases (ha.trans hab).eq_or_lt with he | hp
  · have : a = 0 := by linarith
    simp [this, ← he, h.zero]
  have hr : a / b ≤ 1 := (div_le_one hp).mpr hab
  have hc := h.concave.2 (show b ∈ Icc (0:ℝ) 1 from ⟨hp.le,hb⟩)
    (left_mem_Icc.mpr zero_le_one) (div_nonneg ha hp.le) (sub_nonneg.mpr hr)
    (add_sub_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h.zero,mul_zero,add_zero,
    add_zero, div_mul_cancel₀ _ hp.ne'] at hc
  rw [div_mul_eq_mul_div] at hc
  exact (div_le_iff₀ hp).mp hc |>.trans_eq (mul_comm _ _)

theorem sub_le (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : ω b - ω a ≤ ω (b-a) := by
  rcases (ha.trans hab).eq_or_lt with he | hp
  · have : a = 0 := by linarith
    simp [this, ← he, h.zero]
  apply le_of_mul_le_mul_left _ hp
  nlinarith [h.chord ha hab hb, h.chord (sub_nonneg.mpr hab) (sub_le_self b ha) hb]

theorem osc (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hd : |a-b| ≤ d) (hd' : d ≤ 1) : |ω a - ω b| ≤ ω d := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.mono ha hb hab)),neg_sub]
    rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at hd
    exact (h.sub_le ha.1 hab hb.2).trans
      (h.mono ⟨sub_nonneg.mpr hab,hd.trans hd'⟩ ⟨hd0,hd'⟩ hd)
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.mono hb ha hba))]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hd
    exact (h.sub_le hb.1 hba ha.2).trans
      (h.mono ⟨sub_nonneg.mpr hba,hd.trans hd'⟩ ⟨hd0,hd'⟩ hd)

theorem primitive_lower (hr : r ∈ Icc (0:ℝ) 1) : r * ω r / 2 ≤ primitive ω r := by
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, primitive]
  have ht : (∫ t in (0:ℝ)..r, t * ω r) ≤ (∫ t in (0:ℝ)..r, r * ω t) := by
    apply intervalIntegral.integral_mono_on hr.1
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
      ((continuousOn_const.mul (h.continuous.mono (Icc_subset_Icc le_rfl hr.2))).intervalIntegrable_of_Icc hr.1)
    exact fun t htr => h.chord htr.1 htr.2 hr.2
  rw [intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const_mul] at ht
  apply le_of_mul_le_mul_left _ hp
  unfold primitive
  linarith

theorem primitive_sq (hr : r ∈ Icc (0:ℝ) 1) : r^2 / 2 ≤ primitive ω r :=
  le_trans (by nlinarith [h.id_le hr, hr.1] : r^2 / 2 ≤ r * ω r / 2) (h.primitive_lower hr)

theorem primitive_le_id (hr : r ∈ Icc (0:ℝ) 1) : primitive ω r ≤ r := by
  have hw := h.mono hr (right_mem_Icc.mpr zero_le_one) hr.2
  rw [h.one] at hw
  exact (h.primitive_le hr).trans (mul_le_of_le_one_right hr.1 hw)

theorem increment (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a) * ω a ≤ primitive ω b - primitive ω a := by
  have h₁ := h.int le_rfl ha (hab.trans hb)
  have h₂ := h.int ha hab hb
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  have hl := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := ω a))
    h₂ (fun t ht => h.mono ⟨ha,hab.trans hb⟩ (Icc_subset_Icc ha hb ht) ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl
  unfold primitive
  linarith

theorem slope_cont : Continuous (oddSlope ω) := by
  have hclip : Continuous clip := (continuous_id.max continuous_const).min continuous_const
  have hω := h.continuous.comp_continuous hclip clip_mem
  exact hω.sub (hω.comp continuous_neg)

theorem slope_eq (ht : t ∈ Icc (0:ℝ) 1) : oddSlope ω t = ω t := by
  simp [oddSlope,clip,max_eq_left ht.1,min_eq_left ht.2,
    max_eq_right (neg_nonpos.mpr ht.1),h.zero]

theorem slope_bdd (t : ℝ) : |oddSlope ω t| ≤ 1 := by
  have hl (y : ℝ) := (clip_mem y).1.trans (h.id_le (clip_mem y))
  have hu (y : ℝ) : ω (clip y) ≤ 1 :=
    (h.mono (clip_mem y) (right_mem_Icc.mpr zero_le_one) (clip_mem y).2).trans_eq h.one
  rw [oddSlope,abs_le]
  constructor <;> linarith [hl t,hl (-t),hu t,hu (-t)]

theorem slope_modulus (hd : |t-u| ≤ d) (hd' : d ≤ 1) :
    |oddSlope ω t - oddSlope ω u| ≤ 2 * ω d := by
  have h₁ := h.osc (clip_mem t) (clip_mem u) ((clip_dist t u).trans hd) hd'
  have h₂ := h.osc (clip_mem (-t)) (clip_mem (-u)) ((clip_dist _ _).trans
    (show |(-t) - (-u)| ≤ d by rw [neg_sub_neg,abs_sub_comm]; exact hd)) hd'
  rw [oddSlope,oddSlope,abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem even_deriv (t : ℝ) : HasDerivAt (evenU ω) (oddSlope ω t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.slope_cont.intervalIntegrable _ _)
    (h.slope_cont.stronglyMeasurableAtFilter _ _) h.slope_cont.continuousAt

theorem even_c1 : ContDiff ℝ 1 (evenU ω) := by
  rw [contDiff_one_iff_deriv]
  have he : deriv (evenU ω) = oddSlope ω := funext (fun t => (h.even_deriv t).deriv)
  rw [he]
  exact ⟨fun t => (h.even_deriv t).differentiableAt, h.slope_cont⟩

theorem even_lipschitz (a b : ℝ) : |evenU ω a - evenU ω b| ≤ |a-b| := by
  have hc (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : ‖deriv (evenU ω) t‖ ≤ 1 := by
    rw [(h.even_deriv t).deriv,Real.norm_eq_abs]
    exact h.slope_bdd t
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (h.even_deriv t).differentiableAt) hc (mem_univ b) (mem_univ a)

theorem even_eq (ht : |t| ≤ 1) : evenU ω t = primitive ω |t| := by
  have he : evenU ω t = evenU ω |t| := by
    rcases le_total 0 t with hp | hn
    · rw [abs_of_nonneg hp]
    rw [abs_of_nonpos hn,evenU_neg]
  rw [he,evenU,primitive]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (abs_nonneg t)]
  exact fun u hu => h.slope_eq (Icc_subset_Icc le_rfl ht hu)

theorem even_sq (ht : |t| ≤ 1) : t^2 / 2 ≤ evenU ω t := by
  rw [h.even_eq ht, ← sq_abs t]
  exact h.primitive_sq ⟨abs_nonneg _,ht⟩

theorem even_nonneg (ht : |t| ≤ 1) : 0 ≤ evenU ω t :=
  le_trans (by positivity) (h.even_sq ht)

theorem even_le (ht : |t| ≤ 1) : evenU ω t ≤ |t| := by
  rw [h.even_eq ht]
  exact h.primitive_le_id ⟨abs_nonneg t,ht⟩

theorem even_zero_iff (ht : |t| ≤ 1) : evenU ω t = 0 ↔ t = 0 := by
  constructor
  · intro he
    by_contra hn
    exact (h.primitive_pos (abs_pos.mpr hn) ht).ne (he.symm.trans (h.even_eq ht))
  · rintro rfl
    exact evenU_zero ω

theorem slope_zero_iff (ht : |t| ≤ 1) : oddSlope ω t = 0 ↔ t = 0 := by
  constructor
  · intro he
    by_contra hn
    have hh : oddSlope ω |t| = 0 := by
      rcases le_total 0 t with hp | hm
      · rwa [abs_of_nonneg hp]
      rw [abs_of_nonpos hm, oddSlope_neg, he, neg_zero]
    rw [h.slope_eq ⟨abs_nonneg t,ht⟩] at hh
    exact (h.pos (abs_pos.mpr hn) ht).ne' hh
  · rintro rfl
    simp [oddSlope]

theorem half_le : 1 / 2 ≤ primitive ω 1 := by
  simpa only [one_pow] using h.primitive_sq (right_mem_Icc.mpr zero_le_one)

end Modulus
end MountainPasses
