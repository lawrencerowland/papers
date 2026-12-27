import Climb.Walks
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

def outer (p : Plane) := |p.1| ≤ 1.6 ∧ |1+p.2| ≤ 0.5 ∧ (|p.1| = 1.6 ∨ |1+p.2| = 0.5)

theorem outer_in {p : Plane} (h : outer p) : p ∈ frame := by
  obtain ⟨h₁,h₂,_⟩ := h
  rw [← square_eq]
  exact ⟨⟨by linarith [(abs_le.mp h₁).1],by linarith [(abs_le.mp h₁).2]⟩,
    ⟨by linarith [(abs_le.mp h₂).1],by linarith [(abs_le.mp h₂).2]⟩⟩

theorem outer_value (k η i) {p : Plane} (h : outer p) :
    land k η i p = high η 0 (southRing p) := by
  obtain ⟨x,y⟩ := p
  change |x| ≤ 1.6 ∧ |1+y| ≤ 0.5 ∧ (|x| = 1.6 ∨ |1+y| = 0.5) at h
  obtain ⟨hx,hy,hb⟩ := h
  have hh := abs_le.mp hy
  have ht := box_border hb
  rw [south _ _ _ _ (by linarith [hh.2] : y ≤ 0),
    chart_free _ _ _ _ hx (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)
      (.inr ht),high_same η _ 0 (by linarith : 0.1 ≤ layer x (1+y))]
  rfl

theorem outer_leg (he : Small η) (k i) {γ : ℝ → Plane} (h : a ≤ c)
    (hi : ∀ t ∈ Icc a c, outer (γ t))
    (hs : ∀ s t, s ≤ t → span (γ s) (γ t) ≤ t-s)
    (hm : MonotoneOn (southRing ∘ γ) (Icc a c) ∨ AntitoneOn (southRing ∘ γ) (Icc a c)) :
    Can (land k η i) (γ a) (γ c) (c-a) η := by
  have hH := (high_anti he (by norm_num : (0:ℝ) ∈ Ico 0 1)).antitoneOn
  have hT (z) : (southRing ∘ γ) z ∈ Icc (0:ℝ) 1 := layer_range ..
  apply leg h (fun t ht => outer_in (hi t ht)) hs _ he.1.le
  · obtain ⟨ha,hc⟩ := And.intro (hi a ⟨le_rfl,h⟩) (hi c ⟨h,le_rfl⟩)
    rw [outer_value _ _ _ ha,outer_value _ _ _ hc]
    have h1 : high η 0 (southRing (γ a)) ≤ high η 0 0.5 :=
      hH (by norm_num) (hT a) (box_border ha.2.2)
    have h2 : 800-7*η ≤ high η 0 (southRing (γ c)) :=
      near_top he (by norm_num) (box_le hc.1 hc.2.1)
    rw [high_screen] at h1
    linarith
  rcases hm with hl|hl
  · right
    intro s hx t hy hx'
    simp only [Function.comp_apply,outer_value _ _ _ (hi _ hx),outer_value _ _ _ (hi _ hy)]
    exact hH (hT s) (hT t) (hl hx hy hx')
  left
  intro s hx t hy hx'
  simp only [Function.comp_apply,outer_value _ _ _ (hi _ hx),outer_value _ _ _ (hi _ hy)]
  exact hH (hT t) (hT s) (hl hx hy hx')

theorem bypass₁ (he : Small η) (k i) : Can (land k η i) (0,-1.5) (1.6,-1.5) 1.6 η := by
  have h := outer_leg he k i (γ := fun z => (z,-1.5)) (by norm_num : (0:ℝ) ≤ 1.6)
    (by
      intro z hz
      exact ⟨by rw [abs_of_nonneg hz.1]; exact hz.2,by norm_num,Or.inr (by norm_num)⟩)
    (by intro s t hst; simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]) (Or.inl (by
      intro s hs t ht hst
      exact layer_le_x _ (by rw [abs_of_nonneg hs.1,abs_of_nonneg ht.1];exact hst : |s| ≤ |t|)))
  rwa [sub_zero] at h

theorem bypass₂ (he : Small η) (k i) : Can (land k η i) (1.6,-1.5) (1.6,-1) 0.5 η := by
  have h := outer_leg he k i (γ := fun z => (1.6,z)) (by norm_num : (-1.5:ℝ) ≤ -1)
    (by
      intro z hz
      exact ⟨by norm_num,abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩,Or.inl (by norm_num)⟩)
    (by intro s t hst; simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]) (Or.inr (by
      intro s hs t ht hst
      apply layer_le_y
      change |1+t| ≤ |1+s|
      rw [abs_of_nonpos (by linarith [ht.2] : 1+t ≤ 0),abs_of_nonpos (by linarith [hs.2] : 1+s ≤ 0)]
      linarith))
  rwa [show (-1:ℝ)- -1.5 = 0.5 by ring] at h

theorem bypass₃ (he : Small η) (k i) : Can (land k η i) (1.6,-1) (1.6,-0.5) 0.5 η := by
  have h := outer_leg he k i (γ := fun z => (1.6,z)) (by norm_num : (-1:ℝ) ≤ -0.5)
    (by
      intro z hz
      exact ⟨by norm_num,abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩,Or.inl (by norm_num)⟩)
    (by intro s t hst; simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]) (Or.inl (by
      intro s hs t ht hst
      apply layer_le_y
      change |1+s| ≤ |1+t|
      rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ 1+t),abs_of_nonneg (by linarith [hs.1] : 0 ≤ 1+s)]
      linarith))
  rwa [show (-0.5:ℝ)- -1 = 0.5 by ring] at h

theorem bypass₄ (he : Small η) (k i) : Can (land k η i) (1.6,-0.5) (0,-0.5) 1.6 η := by
  have h := outer_leg he k i (γ := fun z => (-z,-0.5)) (by norm_num : (-1.6:ℝ) ≤ 0)
    (by
      intro z hz
      exact ⟨by rw [abs_neg,abs_of_nonpos hz.2]; linarith [hz.1],by norm_num,Or.inr (by norm_num)⟩)
    (by intro s t hst; simp [span];rw [abs_of_nonneg (by linarith : 0 ≤ -s+t)];linarith) (Or.inr (by
      intro s hs t ht hst
      apply layer_le_x
      change |-t| ≤ |-s|
      rw [abs_neg,abs_neg,abs_of_nonpos hs.2,abs_of_nonpos ht.2]
      linarith))
  simpa only [neg_neg,neg_zero,zero_sub] using h

theorem bypass (he : Small η) (k i) : Can (land k η i) (0,-1.5) Q 6.7 (400-2*η) := by
  have h := ((((bypass₁ he k i).join (bypass₂ he k i)).join (bypass₃ he k i)).join
    (bypass₄ he k i)).join (finish he k i)
  convert h using 1 <;> ring

theorem fast_finish (he : Small η) (k i) : Can (land k η i) (-0.5,-0.5) Q 3 (400-5*η) := by
  have h := outer_leg he k i (γ := fun z => (z,-0.5)) (by norm_num : (-0.5:ℝ) ≤ 0)
    (by
      intro z hz
      exact ⟨abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩,by norm_num,Or.inr (by norm_num)⟩)
    (by intro s t hst; simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]) (Or.inr (by
      intro s hs t ht hst
      apply layer_le_x
      change |t| ≤ |s|
      rw [abs_of_nonpos hs.2,abs_of_nonpos ht.2]
      linarith))
  convert h.join (finish he k i) using 1 <;> ring

end Climb.Ring
