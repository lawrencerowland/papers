import ChangingMaps
/-! All the original target tests and all the original finite bounds are read from the same starting tape. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}

theorem shrink_tuple {L : Set X} {n : ℕ} {x : Fin (n+1) → X}
    (h : L.Nonempty) (d : L ⊆ range x) :
    ∃ z : Fin (n+1) → X, range z = L := by
  obtain ⟨b,r⟩ := h
  let z := fun i => if x i ∈ L then x i else b
  refine ⟨z,Subset.antisymm (range_subset_iff.mpr fun i => ?_) ?_⟩
  · change (if x i ∈ L then x i else b) ∈ L
    split <;> assumption
  · intro y a
    obtain ⟨j,rfl⟩ := d a
    exact ⟨j,if_pos a⟩

theorem same_targets [SecondCountableTopology X] (a : realisesLists u c (recordSets T v))
    (h : Continuous c) (e : Surjective c) (q : P) (D : Set X) :
    Chorus.found nextBit (u q) (restricted c D) ↔ Chorus.found (T q) (v q) D := by
  rw [permitted_lists a h e]
  constructor
  · rintro ⟨y,l,b⟩
    exact ⟨_,b,l⟩
  · rintro ⟨L,b,l⟩
    obtain ⟨y,rfl⟩ := enumerate l.1 l.2.1
    exact ⟨_,l,b⟩

theorem same_bounds [SecondCountableTopology X] (a : realisesLists u c (recordSets T v))
    (e : Surjective c) (q : P) (D : Set X) (n : ℕ) :
    finiteTest nextBit (u q) (restricted c D) n ↔ finiteTest (T q) (v q) D n := by
  rw [permitted_tuples a e]
  constructor
  · rintro ⟨x,d,y,b,w⟩
    have r := closure_minimal w (finite_range x).isClosed
    obtain ⟨z,h⟩ := shrink_tuple ((range_nonempty y).mono subset_closure) r
    exact ⟨z,by rw [h];exact ⟨r.trans d,b⟩⟩
  · rintro ⟨x,d,b⟩
    obtain ⟨y,h⟩ := enumerate b.1 b.2.1
    exact ⟨x,d,y,show Chorus.carries _ _ (closure (range y)) by rwa [h],
      by rw [← h];exact subset_closure⟩

theorem same_returns [CompactSpace X] [SecondCountableTopology X]
    (a : realisesLists u c (recordSets T v)) (h : Continuous c) (e : Surjective c)
    (r : continuousFamily T) (q : P) {D : Set X} (b : IsClopen D) :
    Diary nextBit (u q) (restricted c D) ∈ central ↔ Diary (T q) (v q) D ∈ central := by
  rw [Chorus.target (at_setting r q) b,Chorus.target continuous_next
    (show IsClopen (restricted c D) from half_clopen.inter (b.preimage (output_cont h)))]
  exact same_targets a h e q D
end
end Lens

#print axioms Lens.shrink_tuple
#print axioms Lens.same_targets
#print axioms Lens.same_bounds
#print axioms Lens.same_returns
