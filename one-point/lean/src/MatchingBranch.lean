import WrongBranch
/-! When a whole section agrees with the requested code, every positive iterate avoids that removal. A carrying set of the right colours suffices. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n i j m k t : ℕ} {g h y z w : Hue} {D E : Shade}
variable (key₀ : Word)
variable [Layout] {x v : Tape} {A B : Bank} {s : Word} {K J U V : Set Tape} {r : ℕ → ℕ}


theorem safe_section (B : Bank) (s : Word) (q : g ∈ locked w) (u : z ∈ locked w)
    (p : 0 < t) : nextBit^[t] (litTape B s z g) ∈ letsThrough key₀ w := by
  apply enters_when_clear key₀ _ (lit_aligned _ _ _ _) p
  intro i b
  have h : t ≤ placeOf w i := by have := place_high w i;omega
  rw [section_tail B s z g p h,q i,u i,sub_self]

theorem safe_marks (a : x ∈ board) (e : irredundant nextBit x K) (b : K ⊆ torch)
    (d : screen '' K ⊆ locked w) (p : 0 < t) :
    MapsTo nextBit^[t] K (letsThrough key₀ w) := by
  obtain ⟨A,rfl⟩ := a
  obtain ⟨C,s,z,i,_,rfl⟩ := all_minimal.mp ⟨b,e⟩
  rw [plan_spectrum] at d
  rintro _ ⟨g,q,rfl⟩
  exact safe_section key₀ _ _ (d q) (d (anchor_required _ _ _ _)) p

theorem matched_enters (d : largeSteps r) (a : x ∈ board)
    (b : Chorus.found nextBit x (screened (allowance z ∩ locked (keyed w)))) :
    compactEntry nextBit x (secondTarget key₀ r z w) := by
  obtain ⟨K,l,h⟩ := b
  obtain ⟨J,e,p⟩ := pare h
  have o : J ⊆ torch := fun _ q => (l (e q)).1
  have i : screen '' J ⊆ locked (keyed w) := image_subset_iff.mpr fun _ q => (l (e q)).2.2
  apply (compact_entry_iff continuous_next).mpr
  obtain ⟨A,rfl⟩ := a
  have b : J ⊆ screened (allowance z) := fun _ q => ⟨o q,(l (e q)).2.1⟩
  have r' := enters_dial d first_rules.1 first_rules.2 (allowance_out _) p (Or.inr (Or.inr b))
  refine ⟨J,p.1,?_⟩
  intro V v w'
  obtain ⟨t,⟨j,_,u⟩,_⟩ := entry_multiple continuous_next (((same_dial d).2.1 z).2.1)
    p.1 r' v w' (show 0 < 1 by decide)
  have c := safe_marks key₀ (mem_range_self A) p o i j
  exact ⟨t,fun _ m => ⟨(u _ m).1,(u _ m).2,c m⟩⟩
end
end Lens

#print axioms Lens.safe_section
#print axioms Lens.safe_marks
#print axioms Lens.matched_enters
