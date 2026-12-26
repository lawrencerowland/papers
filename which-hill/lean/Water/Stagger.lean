import Water.ThreeRows

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Stagger the mark distances on the three rows. The ranges
of possible sums for an ambiguous reading are disjoint. -/

def sites (k d : ℝ) : Finset Plane :=
  (wings (k-d) (1-1000*d) ∪ wings k (1-2000*d)) ∪ wings (k+d) (1-3000*d)

theorem wings_card (i b : ℝ) : (wings i b).card ≤ 2 := by
  unfold wings
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem sites_card (k d : ℝ) : (sites k d).card ≤ 6 := by
  have bound (i a j b h c : ℝ) :
      ((wings i a ∪ wings j b) ∪ wings h c).card ≤ 6 :=
    (Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add (wings_card _ _) (wings_card _ _)))
      (wings_card _ _))
  exact bound _ _ _ _ _ _

theorem StripGrid.sites_ok (hg : StripGrid k d) (hr : 0 < r)
    (hk : max 128 r⁻¹+1 < k) :
    ∀ p ∈ sites k d, p ∈ frame ∧ p.1 ∈ Ioo 0 r := by
  have hd := hg.pos
  have ht := hg.tiny
  intro p hp
  simp only [sites,Finset.mem_union] at hp
  rcases hp with (h|h)|h
  · exact wings_ok (by linarith) hr ⟨by linarith,by linarith⟩ _ h
  · exact wings_ok (by linarith) hr ⟨by linarith,by linarith⟩ _ h
  exact wings_ok (by linarith) hr ⟨by linarith,by linarith⟩ _ h

theorem ambig_bound (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (hi : |i-k| ≤ d) (hb : b ∈ Ioo (0:ℝ) 1)
    (hb' : 1-3000*d ≤ b) (he : equivalentAt (wings i b) u v) :
    unitShift i u = unitShift i v ∨ |centreSum k u v-2*b| ≤ 400*d := by
  have ht := (abs_sub_abs_le_abs_sub _ _).trans (hg.step hi hu)
  have hp : |unitShift i u| < 1+b := by linarith [hg.upper hu,hg.pos]
  rcases fork (hg.near hi) hb hp he with h|h
  · exact Or.inl h
  right
  change centreSum i u v = 2*b at h
  rw [← h]
  exact around_sum hg hu hv hi

theorem ordered_cases (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (h : u < v) (he : equivalentAt (sites k d) u v) : False := by
  have hp := hg.pos
  have ht := hg.tiny
  have hl : |k-d-k| ≤ d := by rw [abs_le];constructor <;> linarith
  have hc : |k-k| ≤ d := by simp [hp.le]
  have hr : |k+d-k| ≤ d := by rw [add_sub_cancel_left,abs_of_pos hp]
  have h₁ := ambig_bound hg hu hv hl
    (show 1-1000*d ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    (by linarith) (he.shrink (by intro p ha; simp [sites,ha]))
  have h₂ := ambig_bound hg hu hv hc
    (show 1-2000*d ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    (by linarith) (he.shrink (by intro p ha; simp [sites,ha]))
  have h₃ := ambig_bound hg hu hv hr
    (show 1-3000*d ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    le_rfl (he.shrink (by intro p ha; simp [sites,ha]))
  simp only [abs_le] at h₁ h₂ h₃
  rcases h₁ with a|a <;> rcases h₂ with b|b <;> rcases h₃ with c|c
  · exact all_three_agree hg hu hv h b c a
  · exact one_missing hg hu hv h hl hc (by linarith) a b (abs_le.mpr
      ⟨by linarith [c.1],by linarith [c.2]⟩)
  · exact one_missing hg hu hv h hl hr (by linarith) a c (abs_le.mpr
      ⟨by linarith [b.1],by linarith [b.2]⟩)
  · linarith [b.1,c.2]
  · exact one_missing hg hu hv h hc hr (by linarith) b c (abs_le.mpr
      ⟨by linarith [a.1],by linarith [a.2]⟩)
  · linarith [a.1,c.2]
  · linarith [a.1,b.2]
  linarith [a.1,b.2]

theorem sites_identify (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (he : equivalentAt (sites k d) u v) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · exact (ordered_cases hg hu hv h he).elim
  · exact h
  exact (ordered_cases hg hv hu h (fun _ hp => (he _ hp).symm)).elim

end Water.Track
