import PareInspections
import EntryBasis
/-! For each finite group size the inside version has exactly the original entry price. No compactness of the list of all possible plans is assumed. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem approach_inspects (c : Continuous T) (o : IsOpen U) (h : Chorus.carries T x K)
    (a : approaches T K U) : inspectsFromInside T x K U := by
  intro F d _ V l w
  obtain ⟨i,m⟩ := a _ l w
  apply (shift_move c h (l.inter o) m).weaken
  rintro t ⟨p,z,v⟩
  refine ⟨p,fun y b => ?_⟩
  rcases d b with rfl|g
  · exact z
  exact v y g

theorem finite_inside_iff (c : Continuous T) (o : IsOpen U) (f : K.Finite) :
    inspectsFromInside T x K U ↔ Chorus.carries T x K ∧ approaches T K U := by
  refine ⟨?_,fun h => approach_inspects c o h.1 h.2⟩
  intro h
  have d := h _ Subset.rfl (f.insert x)
  refine ⟨(finite_twins c f).mp ?_,fun V l b => ?_⟩
  · intro F s _ V l b
    apply (d _ l b).weaken
    rintro _ ⟨p,e⟩
    exact ⟨p,(e (mem_insert _ _)).1,fun _ r => (e (mem_insert_of_mem _ (s r))).1⟩
  obtain ⟨t,_,_,g⟩ := (d V l b).late 0
  exact ⟨t,fun _ r => g (mem_insert_of_mem _ r)⟩

theorem finite_inside_price [PolishSpace X] (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (n : ℕ) :
    entryCost T x U n ↔ ∃ y : Fin (n+1) → X, inspectsFromInside T x (range y) U := by
  rw [entry_tuple c m o]
  exact exists_congr fun _ => (finite_inside_iff c o (finite_range _)).symm
end
end Lens

#print axioms Lens.approach_inspects
#print axioms Lens.finite_inside_iff
#print axioms Lens.finite_inside_price
