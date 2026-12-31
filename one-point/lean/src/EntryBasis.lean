import PriceByLayer
/-! A countable test for approaching through an open set. It avoids a parameter-dependent closure in the Borel calculation. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Chorus
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [PolishSpace X]
variable {T : X → X} {v : P → X} {O : P → Set X} {U : Set X} {x : X} {n m : ℕ}

theorem entry_tuple [CompactSpace X] (t : Continuous T) (h : Minimal T) (o : IsOpen U) :
    entryCost T x U n ↔ ∃ y : Fin (n+1) → X, carries T x (range y) ∧ approaches T (range y) U := by
  constructor
  · rintro ⟨y,_,d,b⟩
    exact ⟨y,d,b⟩
  rintro ⟨y,g,j⟩
  obtain ⟨K,r,u,v,a⟩ := thin_entry t h o (finite_range _) g j
  obtain ⟨z,rfl⟩ := name_subplan r u
  exact ⟨z,v,u.1,a⟩

theorem entry_up (h : n ≤ m) (a : entryCost T x U n) : entryCost T x U m := by
  obtain ⟨y,b,g,d⟩ := a
  let f : Fin (m+1) → Fin (n+1) := fun i => if q : i.val < n+1 then ⟨i.val,q⟩ else 0
  have e : Surjective f := by
    intro j
    exact ⟨Fin.castLE (Nat.succ_le_succ h) j,by simp [f]⟩
  refine ⟨y ∘ f,?_⟩
  rw [e.range_comp]
  exact ⟨b,g,d⟩

def enterBasis (T : X → X) (y : Fin (n+1) → X) (U : Set X) :=
  ∀ d : Fin (n+1) → ↥(countableBasis X), (∀ i, y i ∈ (d i).val) →
    ∃ t : ℕ, ∀ i, T^[t] (y i) ∈ (⋃ j, (d j).val) ∩ U

theorem entry_basis (T : X → X) (y : Fin (n+1) → X) (U : Set X) :
    approaches T (range y) U ↔ enterBasis T y U := by
  constructor
  · intro h d e
    have o : IsOpen (⋃ i, (d i).val) :=
      isOpen_iUnion fun i => isOpen_of_mem_countableBasis (d i).property
    obtain ⟨t,r⟩ := h _ o (range_subset_iff.mpr fun i => mem_iUnion.mpr ⟨i,e i⟩)
    exact ⟨t,fun i => r (mem_range_self i)⟩
  intro h V o e
  choose d b r f using fun i => (isBasis_countableBasis X).mem_nhds_iff.mp
    (o.mem_nhds (e (mem_range_self (f:=y) i)))
  obtain ⟨t,w⟩ := h (fun i => ⟨d i,b i⟩) r
  refine ⟨t,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨iUnion_subset f (w i).1,(w i).2⟩
end
end Lens

#print axioms Lens.entry_tuple
#print axioms Lens.entry_up
#print axioms Lens.entry_basis
