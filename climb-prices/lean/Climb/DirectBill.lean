import Climb.Diagonal
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

open Climb.Ring

theorem sunk (he : Small η) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    depth η 0 (long t)*stripe η t - depth η 0 (long s)*stripe η s ≤
      spent η 0 (long t) - spent η 0 (long s) := by
  have ha : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have hb : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  have hm : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have hl := long_mono ha hb hst
  have hu := spent_mono he hm hl
  have hv := returned_mono he hm hl
  have hf := diag_range he hb
  have hh : depth η 0 (long t)-depth η 0 (long s) ≤ spent η 0 (long t)-spent η 0 (long s) := by
    rw [depth_parts,depth_parts]
    linarith
  have h₁ := (mul_le_mul_of_nonneg_right hh hf.1).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr hu) hf.2)
  have h₂ := mul_le_mul_of_nonneg_left (stripe_anti he ha hb hst) (depth_range he hm (long s)).1
  linarith

theorem diag_account (he : Small η) (k i) :
    Account (land k η i ∘ fun s => (s-1,s-1)) 0 1 (412+50*η) := by
  refine ⟨fun z => spent η 0 (long z) - baseline η z,?_,?_⟩
  · simp only [baseline,long_one (by norm_num : (1:ℝ) ≤ |1|),long_zero,
      high_valley,high_top,spent,l1 (by norm_num : (0:ℝ) ≤ 0.1),
      l2 (by norm_num : (0:ℝ) ≤ 0.2),h1 (by norm_num : (0.2:ℝ) ≤ 1),
      h2 (by norm_num : (0.25:ℝ) ≤ 1),mark]
    linarith
  intro s t hs hst ht
  have ha : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have hb : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  simp only [Function.comp_apply,diag_height k η i ha,diag_height k η i hb]
  exact ⟨sub_le_sub (spent_mono he (by norm_num) (long_mono ha hb hst))
    (baseline_anti he ha hb hst),by linarith [sunk he hs hst ht]⟩

theorem downhill (N : Ruler) (he : Small η) (k i) :
    legible N (land k η i) P (0,0) N.diag (412+50*η) := by
  have H := segment (N := N) (by linarith [N.diag_range.1] : 0 < N.diag) (γ := fun s => (s-1,s-1))
    (by
      intro s hs
      have h : s-1 ∈ strip := ⟨by linarith [hs.1],by linarith [hs.2]⟩
      exact on_frame h h)
    (by
      intro s t
      simp only [Ruler.step,sub_sub_sub_cancel_right,N.along,mul_comm,le_refl]) (diag_account he k i)
  simpa only [zero_sub,sub_self,P] using H

end Climb.Map
