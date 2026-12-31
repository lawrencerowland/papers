import SelectedTests
/-! The dates test factors through regularisation. Countably many questions suffice along any single orbit, with the clock restarted. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem selected_equal (c : Continuous T) (m : Minimal T) (o : IsOpen U) (w : IsOpen V)
    (d : Dense J) :
    closure U = closure V ↔ ∀ x ∈ J, ∀ A, observes T x U A ↔ observes T x V A := by
  constructor
  · intro h x _ A
    exact ⟨selected_order c m w h.subset x A,selected_order c m o h.symm.subset x A⟩
  intro h
  exact Subset.antisymm ((selected_iff c m o w d).mpr (fun x g A => (h x g A).mp))
    ((selected_iff c m w o d).mpr (fun x g A => (h x g A).mpr))

theorem restarted {B : Set (Set X)} (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (w : IsOpen V) (b : IsTopologicalBasis B) (x : X) :
    closure U ⊆ closure V ↔ ∀ i : ℕ, ∀ W ∈ B, T^[i] x ∈ W →
      observes T (T^[i] x) U (Diary T (T^[i] x) W) →
      observes T (T^[i] x) V (Diary T (T^[i] x) W) := by
  have d : Dense (range (fun i : ℕ => T^[i] x)) := by
    apply dense_iff_inter_open.mpr
    intro E a e
    obtain ⟨i,_,v⟩ := m x E a e
    exact ⟨_,v,mem_range_self _⟩
  rw [basic_order c m o w b d]
  exact ⟨fun h i => h _ (mem_range_self i),by rintro h _ ⟨i,rfl⟩;exact h i⟩

theorem dates_order (c : Continuous T) (m : Minimal T) (w : IsOpen V)
    (h : closure U ⊆ closure V) (x : X) :
    Diary T x U ∈ central → Diary T x V ∈ central := by
  simpa only [observes,inter_univ] using selected_order c m w h x univ

theorem through_regularisation (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (x : X) :
    Diary T x U ∈ central ↔ Diary T x (interior (closure U)) ∈ central := by
  exact ⟨larger_diary (interior_maximal subset_closure o),
    dates_order c m o (closure_minimal interior_subset isClosed_closure) x⟩

theorem open_core (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (h : Chorus.found T x (interior (closure U))) : Diary T x U ∈ central :=
  (through_regularisation c m o x).mpr (Chorus.enough c isOpen_interior h)

theorem open_closure (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : IsOpen (closure U)) (x : X) :
    Diary T x U ∈ central ↔ Chorus.found T x (closure U) := by
  rw [through_regularisation c m o x,v.interior_eq]
  exact Chorus.target c ⟨isClosed_closure,v⟩
end
end Lens

#print axioms Lens.selected_equal
#print axioms Lens.restarted
#print axioms Lens.dates_order
#print axioms Lens.through_regularisation
#print axioms Lens.open_core
#print axioms Lens.open_closure
