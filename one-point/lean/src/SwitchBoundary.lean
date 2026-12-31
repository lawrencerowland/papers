import Switching
/-! On the common cut the open target tests the intersection and its closure tests the union. Both assertions hold for all budgets and for the actual irredundant sets. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}

def alternating (r : ℕ → ℕ) (I : Dates) :=
  r 0 = 0 ∧ StrictMono r ∧ reachesEverywhere r ∧ I.Infinite ∧ Iᶜ.Infinite

theorem some_alternation : ∃ r I, alternating r I := by
  obtain ⟨r,e,g,a,_⟩ := prepared_layers
  exact ⟨r,share 0,e,g,a,share_infinite _,(share_infinite 1).mono
    (fun _ b d => Set.disjoint_left.mp (share_disjoint (Nat.zero_ne_one)) d b)⟩

theorem either_layer (v : alternating r I) (l : x ∈ torch) (z : x ∉ alignedStarts) :
    x ∈ layers r I ∨ x ∈ layers r Iᶜ := by
  have q : x ∈ layers r univ := by rw [all_layers v.1 v.2.1];exact ⟨l,z⟩
  obtain ⟨n,_,a⟩ := mem_iUnion₂.mp q
  by_cases p : n ∈ I
  · exact Or.inl (mem_iUnion₂.mpr ⟨_,p,a⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨n,p,a⟩)

theorem regular_switch (v : alternating r I) (b : IsClopen D) (d : IsClopen E) :
    interior (closure (switchLamp r I D E)) = switchLamp r I D E := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure (switch_open _ _ b d))
  intro x u
  have h : x ∈ closure (switchLamp r I D E) := interior_subset u
  have t : x ∈ torch := (closure_minimal (switch_sub _ _ _ _)
    (screen_closed_open (b.union d)).1 h).1
  obtain ⟨e,g,a,p,j⟩ := v
  by_cases q : x ∈ alignedStarts
  · have m := interior_both g a p b ⟨t,q⟩ u
    rw [switch_symm] at u
    have l := interior_both g a j d ⟨t,q⟩ u
    exact (switch_initial _ _ _ _ q).mpr ⟨t,m.2,l.2⟩
  rcases either_layer ⟨e,g,a,p,j⟩ t q with s|s
  · exact (switch_layer g s).mpr (closed_layer g b s h)
  · rw [switch_symm] at h ⊢
    exact (switch_layer g s).mpr (closed_layer g d s h)

def identicalMarks (x : Tape) (U V : Set Tape) :=
  (Chorus.found nextBit x U ↔ Chorus.found nextBit x V) ∧
  (∀ n, finiteTest nextBit x U n ↔ finiteTest nextBit x V n) ∧
  ∀ K, irredundant nextBit x K → (K ⊆ U ↔ K ⊆ V)

theorem switch_marks (v : alternating r I) (b : IsClopen D) (d : IsClopen E)
    (q : x ∈ alignedStarts) :
    identicalMarks x (switchLamp r I D E) (screened (D ∩ E)) ∧
    identicalMarks x (closure (switchLamp r I D E)) (screened (D ∪ E)) :=
  ⟨cut_agreement q (fun _ t => switch_initial _ _ _ _ t),
    cut_agreement q (fun _ t => switch_limit v.2.2.1 v.2.2.2.1 v.2.2.2.2 b d t)⟩

theorem switch_sufficient (v : alternating r I) (b : IsClopen D) (d : IsClopen E)
    (q : rankReady x) (u : Chorus.found nextBit x (screened D) ∨ Chorus.found nextBit x (screened E)) :
    Diary nextBit x (switchLamp r I D E) ∈ central := by
  rcases u with l|l
  · exact larger_diary (left_part _ _ _ _)
      ((screened_layer q b v.2.1 v.2.2.2.1).mpr l)
  · rw [switch_symm]
    exact larger_diary (left_part _ _ _ _)
      ((screened_layer q d v.2.1 v.2.2.2.2).mpr l)

end
end Lens

#print axioms Lens.some_alternation
#print axioms Lens.either_layer
#print axioms Lens.regular_switch
#print axioms Lens.switch_marks
#print axioms Lens.switch_sufficient
