import Climb.DirectBill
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

theorem pass_corner (N : Ruler) (he : Small η) (k i) :
    legible N (land k η i) (0,0) (0,0.75) 0.75 0 := by
  have H (z) (hz : z ∈ Icc (0:ℝ) 1) :
      land k η i (0,z) = Ring.high η (mark 1 0) (long (1-z)) := by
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
  have hm' := hm.mono (show Icc (0:ℝ) 0.75 ⊆ Icc 0 1 from Icc_subset_Icc_right (by norm_num))
  have h := leg (γ := fun z => (0,z)) (by norm_num : (0:ℝ) ≤ 0.75)
    (by intro z hz; exact on_frame (by norm_num [strip]) ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    (by intro s t hst; simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]) (Or.inl hm') le_rfl
    (sub_nonpos.mpr (hm' (by norm_num) (by norm_num) (by norm_num)))
  rw [sub_zero] at h
  exact from_road N h

theorem rising (he : Small η) (k i) :
    MonotoneOn (land k η i ∘ fun s => (s,0.75+s/4)) (Icc 0 1) := by
  have H (z) (hz : z ∈ Icc (0:ℝ) 1) :
      land k η i (z,0.75+z/4) = Ring.high η (mark 1 z) (long (1-(0.75+z/4))) := by
    have hx : |z| ≤ 1.2 := by rw [abs_of_nonneg hz.1];linarith [hz.2]
    have hy : long (1-(0.75+z/4)) ≤ 0.1 :=
      (long_mono ⟨by linarith [hz.2],by linarith [hz.1]⟩ (by norm_num)
        (show 1-(0.75+z/4) ≤ 0.25 by linarith [hz.1])).trans quarter.le
    rw [north _ _ _ _ (by linarith [hz.1] : 0 ≤ 0.75+z/4),chart_free _ _ _ _ (by linarith)
      (abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩) (.inl (by rw [layer_mid hx];exact hy)),
      layer_mid hx]
  intro s hs t ht hst
  simp only [Function.comp_apply,H s hs,H t ht]
  have hm : mark 1 t ≤ mark 1 s := by unfold mark; nlinarith [ht.2]
  have hx : s ∈ strip := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine le_trans ?_ (high_weak_mark he hm _)
  apply (high_anti he (mark_range okP hx)).antitoneOn (long_range _) (long_range _)
  exact long_mono ⟨by linarith [ht.2],by linarith [ht.1]⟩
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith)

theorem corner_top (N : Ruler) (he : Small η) (k i) :
    legible N (land k η i) (0,0.75) Q (0.75+0.25*N.diag) 0 := by
  have h : Account (land k η i ∘ fun s => (s,0.75+s/4)) 0 1 0 := by
    refine ⟨fun _ => 0,by simp,?_⟩
    intro s t hs hst ht
    exact ⟨le_rfl,by linarith [rising he k i ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst]⟩
  have H := segment (N := N) (by linarith [N.diag_range.1] : 0 < 0.75+0.25*N.diag)
    (γ := fun s => (s,0.75+s/4))
    (by
      intro s hs
      exact on_frame ⟨by linarith [hs.1],by linarith [hs.2]⟩
        ⟨by linarith [hs.1],by linarith [hs.2]⟩)
    (by
      intro s t
      simp only [Ruler.step,add_sub_add_left_eq_sub,← sub_div]
      exact N.slant _) h
  simpa only [zero_div,add_zero,show (0.75:ℝ)+1/4 = 1 by ring,Q] using H

def quick (N : Ruler) := 1.5+1.25*N.diag

theorem quick_walk (N : Ruler) (he : Small η) (k i) :
    fitsR N (land k η i) (quick N) (412+50*η) := by
  have hh := ((downhill N he k i).join (pass_corner N he k i)).join (corner_top N he k i)
  rwa [add_zero,add_zero,show N.diag+0.75+(0.75+0.25*N.diag) = quick N by unfold quick;ring] at hh

end Climb.Map
