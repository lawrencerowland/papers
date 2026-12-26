import Water.OneMiddle

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Two pairs of marks, then one central mark. All five locations
are selected together from the given location of a genuine change. -/

def five (k d : ℝ) : Finset Plane :=
  insert (centreMark (k-d)) (wings k (1-2000*d) ∪ wings (k+d) (1-3000*d))

theorem five_size (k d : ℝ) : (five k d).card ≤ 5 := by
  unfold five
  apply (Finset.card_insert_le _ _).trans
  have h := (Finset.card_union_le (wings k (1-2000*d)) (wings (k+d) (1-3000*d))).trans
    (add_le_add (wings_card _ _) (wings_card _ _))
  omega

theorem five_ok (hg : FineGrid k d) (hr : 0 < r)
    (hk : max 128 r⁻¹+1 < k) :
    ∀ p ∈ five k d, p ∈ frame ∧ p.1 ∈ Ioo 0 r := by
  have hd := hg.pos
  have ht := hg.tiny
  intro p hp
  simp only [five,Finset.mem_insert,Finset.mem_union] at hp
  rcases hp with h|h|h
  · rw [h]
    have hz := line_position hr (show max 128 r⁻¹ < k-d by linarith)
    exact ⟨hz.2,hz.1⟩
  · exact wings_ok (by linarith) hr ⟨by linarith,by linarith⟩ _ h
  exact wings_ok (by linarith) hr ⟨by linarith,by linarith⟩ _ h

theorem five_ordered (hg : FineGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (h : u < v) (he : equivalentAt (five k d) u v) : False := by
  have hp := hg.pos
  have ht := hg.tiny
  have hc : |k-k| ≤ d := by simp [hp.le]
  have hr : |k+d-k| ≤ d := by rw [add_sub_cancel_left,abs_of_pos hp]
  have hz := he (centreMark (k-d)) (by simp [five])
  have h₁ := ambig_bound hg.toStripGrid hu hv hc
    (show 1-2000*d ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    (by linarith) (he.shrink (by intro p ha; simp [five,ha]))
  have h₂ := ambig_bound hg.toStripGrid hu hv hr
    (show 1-3000*d ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    le_rfl (he.shrink (by intro p ha; simp [five,ha]))
  simp only [abs_le] at h₁ h₂
  rcases h₁ with a|a <;> rcases h₂ with b|b
  · exact fifth_match hg hu hv h a b hz
  · exact fifth_reflection hg.toStripGrid hu hv h hc (by linarith) a
      (abs_le.mpr ⟨by linarith [b.1],by linarith [b.2]⟩) (by linarith [b.2]) hz
  · exact fifth_reflection hg.toStripGrid hu hv h hr (by linarith) b
      (abs_le.mpr ⟨by linarith [a.1],by linarith [a.2]⟩) (by linarith [a.2]) hz
  linarith [a.1,b.2]

theorem five_identify (hg : FineGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (he : equivalentAt (five k d) u v) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · exact (five_ordered hg hu hv h he).elim
  · exact h
  exact (five_ordered hg hv hu h (fun _ hp => (he _ hp).symm)).elim

theorem five_spots (p : Plane) (hp : 0 < p.1) :
    ∃ A : Finset Plane, A.card ≤ 5 ∧ (∀ q ∈ A, q ∈ frame ∧ q.1 ∈ Ioo 0 (p.1/2)) ∧
      ∃ readDial : ((q : Plane) → q ∈ A → ℝ) → ℝ, ∀ t : ℝ,
        film t p ≠ reference p → readDial (fun q _ => film t q) = Compass.index t := by
  have hr := half_pos hp
  obtain ⟨k,hk,d,hg⟩ := choose_fine (max 128 (p.1/2)⁻¹+1)
  have hg' := five_ok hg hr hk
  have hs := five_size k d
  have hw : panel (five k d) (p.1/2) :=
    ⟨hs.trans (by norm_num),hg',fun _ hu _ hv => five_identify hg hu hv⟩
  refine ⟨_,hs,hg',fun y => lookup (five k d) (fun q => y q.val q.property),?_⟩
  intro t ht
  exact ready hw hr (changed ht).2.le

end Water.Track
