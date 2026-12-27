import Climb.Winding
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

theorem long_mono : MonotoneOn long (Icc 0 1) := by
  intro a ha z hz h
  apply long_shift
  rwa [abs_of_nonneg ha.1,abs_of_nonneg hz.1]

theorem fixed_open (k b η u) (hy : y ∈ Icc (0:ℝ) 1) :
    chart k b η u (centre k (long y)) y = high η (mark u 0) (long y) := by
  rcases le_or_gt (long y) 0.5 with h|h
  · rw [free_chart _ _ _ _ hy.1 h]
    rcases le_or_gt (long y) 0.25 with hl|hl
    · rw [centre_before _ hl]
    rw [high_same η (mark u (centre k (long y))) (mark u 0) (by linarith : 0.1 ≤ long y)]
  have hh := centre_after k (by linarith : 0.35 ≤ long y)
  rw [hh,chart_free _ _ _ _ (by norm_num)
    (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    (.inr (by rw [layer_mid (by norm_num)];exact h.le)),layer_mid (by norm_num)]

theorem row_cost (he : Small η) (k i) (hx : x ∈ Icc (-1:ℝ) 0) :
    Can (land k η i) P (x,-1) (x+1) (η*mark (-1) x) := by
  have H (z) (hz : z ∈ Icc (-1:ℝ) x) : land k η i (z,-1) = 800 - η*mark (-1) z := by
    rw [south _ _ _ _ (by norm_num : (-1:ℝ) ≤ 0),add_neg_cancel,
      chart_axis _ _ _ _ (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2,hx.2]⟩)]
  rw [show x+1 = x-(-1) by ring]
  apply leg (γ := fun z => (z,-1)) hx.1
  · intro z hz
    exact on_frame ⟨by linarith [hz.1],by linarith [hz.2,hx.2]⟩ (by norm_num [strip])
  · intro s t hst
    simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]
  · right
    intro s hs t ht hst
    simp only [Function.comp_apply,H s hs,H t ht]
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left (by unfold mark;nlinarith [hs.1]) he.1.le
  · exact mul_nonneg he.1.le (by unfold mark;positivity)
  rw [peak_left,H x ⟨hx.1,le_rfl⟩]
  linarith

theorem minus_to_pass (he : Small η) (k i) :
    Can (land k η i) (0,-0.5) (0,0) 0.5 (400-6*η) := by
  have H (z) (hz : z ∈ Icc (-0.5:ℝ) 0) :
      land k η i (0,z) = high η (mark (-1) 0) (long (1+z)) := by
    have hu : 0.5 ≤ long (1+z) := long_half.ge.trans
      (long_shift (by rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5)];linarith [hz.1,le_abs_self (1+z)]))
    rw [south _ _ _ _ hz.2,chart_free _ _ _ _ (by norm_num)
      (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
      (.inr (by rw [layer_mid (by norm_num)];exact hu)),layer_mid (by norm_num)]
  have h₀ : (0:ℝ)-(-0.5) = 0.5 := by ring
  have hh : Can (land k η i) (0,-0.5) (0,0) (0-(-0.5)) (400-6*η) := by
    apply leg (γ := fun z => (0,z)) (by norm_num : (-0.5:ℝ) ≤ 0)
    · intro z hz
      exact on_frame (by norm_num [strip]) ⟨by linarith [hz.1],by linarith [hz.2]⟩
    · intro s t hst
      simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]
    · right
      intro s hs t ht hst
      simp only [Function.comp_apply,H s hs,H t ht]
      apply (high_anti he (mark_range okN (by norm_num [strip] : (0:ℝ) ∈ strip))).antitoneOn
        (long_range _) (long_range _)
      exact long_mono ⟨by linarith [hs.1],by linarith [hs.2]⟩
        ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by linarith)
    · linarith [he.2]
    rw [H (-0.5) (by norm_num),H 0 (by norm_num),show (1:ℝ)+-0.5 = 0.5 by norm_num,
      long_half,high_screen,add_zero,long_one (by norm_num),high_valley]
    linarith
  rwa [h₀] at hh

theorem pass_to_north (he : Small η) (k i) :
    Can (land k η i) (0,0) (0,1) 1 0 := by
  have H (z) (hz : z ∈ Icc (0:ℝ) 1) :
      land k η i (0,z) = high η (mark 1 0) (long (1-z)) := by
    have hu := fixed_open 0 i η 1 (show 1-z ∈ Icc (0:ℝ) 1 from
      ⟨by linarith [hz.2],by linarith [hz.1]⟩)
    rw [centre_fixed] at hu
    rw [north _ _ _ _ hz.1,hu]
  have hm : MonotoneOn (land k η i ∘ (fun z => (0,z))) (Icc 0 1) := by
    intro s hs t ht hst
    simp only [Function.comp_apply,H s hs,H t ht]
    apply (high_anti he (mark_range okP (by norm_num [strip] : (0:ℝ) ∈ strip))).antitoneOn
      (long_range _) (long_range _)
    exact long_mono ⟨by linarith [ht.2],by linarith [ht.1]⟩
      ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith)
  have h := leg (γ := fun z => (0,z)) zero_le_one
    (by intro z hz; exact on_frame (by norm_num [strip]) ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    (by intro s t hst; simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]) (Or.inl hm) le_rfl
    (sub_nonpos.mpr (hm (by norm_num) (by norm_num) zero_le_one))
  rwa [sub_zero] at h

theorem north_row (he : Small η) (k i) :
    Can (land k η i) (0,1) Q 1 0 := by
  have H (z) (hz : z ∈ Icc (0:ℝ) 1) : land k η i (z,1) = 800 - η*mark 1 z := by
    rw [north _ _ _ _ (by norm_num : (0:ℝ) ≤ 1),sub_self,
      chart_axis _ _ _ _ (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)]
  have hm : MonotoneOn (land k η i ∘ (fun z => (z,1))) (Icc 0 1) := by
    intro s hs t ht hst
    simp only [Function.comp_apply,H s hs,H t ht]
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left (by unfold mark;nlinarith [ht.2]) he.1.le
  have h := leg (γ := fun z => (z,1)) zero_le_one
    (by intro z hz; exact on_frame ⟨by linarith [hz.1],by linarith [hz.2]⟩ (by norm_num [strip]))
    (by intro s t hst; simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]) (Or.inl hm) le_rfl
    (sub_nonpos.mpr (hm (by norm_num) (by norm_num) zero_le_one))
  rwa [sub_zero] at h

theorem finish (he : Small η) (k i) :
    Can (land k η i) (0,-0.5) Q 2.5 (400-6*η) := by
  have h := ((minus_to_pass he k i).join (pass_to_north he k i)).join (north_row he k i)
  rw [show (0.5:ℝ)+1+1 = 2.5 by norm_num,add_zero,add_zero] at h
  exact h

end Climb.Ring
