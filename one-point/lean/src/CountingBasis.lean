import FiniteSpectrum
/-! A countable basis for the finite carrying tests in any Polish system. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n m k t : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
variable {T : X → X} {x : X} {L : Set X} {u : P → X} {F : ℕ → Set P}
open MeasureTheory

theorem padTuple (h : n ≤ m) (w : finiteTest T x L n) : finiteTest T x L m := by
  obtain ⟨y,a,b⟩ := w
  let f : Fin (m+1) → Fin (n+1) := fun i => if q : i.val < n+1 then ⟨i.val,q⟩ else 0
  have s : Surjective f := by
    intro j
    exact ⟨Fin.castLE (Nat.succ_le_succ h) j,by simp [f]⟩
  refine ⟨y ∘ f,?_⟩
  rw [s.range_comp]
  exact ⟨a,b⟩

variable [PolishSpace X]
def groupVisit (T : X → X) (x : X) (y : Fin (n+1) → X) (V : Set X) :=
  Often fun t => 0 < t ∧ T^[t] x ∈ V ∧ ∀ i, T^[t] (y i) ∈ V

def covering (T : X → X) (x : X) (y : Fin (n+1) → X) :=
  ∀ d : Fin (n+1) → ↥(countableBasis X), (∀ i, y i ∈ (d i).val) →
    groupVisit T x y (⋃ i, (d i).val)

theorem finite_basis (T : X → X) (x : X) (y : Fin (n+1) → X) :
    Chorus.carries T x (range y) ↔ covering T x y := by
  constructor
  · intro h d e
    have o : IsOpen (⋃ i, (d i).val) := isOpen_iUnion fun i => isOpen_of_mem_countableBasis (d i).property
    have a : range y ⊆ ⋃ i, (d i).val := by
      rintro _ ⟨i,rfl⟩
      exact mem_iUnion.mpr ⟨i,e i⟩
    exact (h.2.2 _ o a).weaken fun t b => ⟨b.1,b.2.1,fun i => b.2.2 _ (mem_range_self _)⟩
  · intro h
    refine ⟨(finite_range y).isClosed,range_nonempty y,fun V o e => ?_⟩
    choose d b r f using fun i => (isBasis_countableBasis X).mem_nhds_iff.mp
      (o.mem_nhds (e (mem_range_self (f:=y) i)))
    have a : (⋃ i, d i) ⊆ V := iUnion_subset f
    apply (h (fun i => ⟨d i,b i⟩) r).weaken
    rintro t ⟨l,u,g⟩
    refine ⟨l,a u,?_⟩
    rintro _ ⟨i,rfl⟩
    exact a (g i)

section
variable {D J : Type} [MeasurableSpace D] {R S : D → Prop}
theorem bAll [Countable J] {r : D → J → Prop} (a : ∀ i, MeasurableSet {x | r x i}) :
    MeasurableSet {x | ∀ i, r x i} := by
  rw [setOf_forall];exact MeasurableSet.iInter a

theorem bEx [Countable J] {r : D → J → Prop} (a : ∀ i, MeasurableSet {x | r x i}) :
    MeasurableSet {x | ∃ i, r x i} := by
  rw [setOf_exists];exact MeasurableSet.iUnion a

theorem bImp (a : MeasurableSet {x | R x}) (b : MeasurableSet {x | S x}) :
    MeasurableSet {x | R x → S x} := by
  simp only [imp_iff_not_or,setOf_or]
  exact a.compl.union b

theorem bAnd (a : MeasurableSet {x | R x}) (b : MeasurableSet {x | S x}) :
    MeasurableSet {x | R x ∧ S x} := by
  rw [setOf_and];exact a.inter b

theorem bOften {r : D → ℕ → Prop} (a : ∀ i, MeasurableSet {x | r x i}) :
    MeasurableSet {x | Often (r x)} := by
  simp only [Often,setOf_exists,setOf_forall,setOf_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (a _))
end
end
end Lens

#print axioms Lens.padTuple
#print axioms Lens.finite_basis
#print axioms Lens.bAll
#print axioms Lens.bEx
#print axioms Lens.bImp
#print axioms Lens.bAnd
#print axioms Lens.bOften
