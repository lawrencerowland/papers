import CountingBasis
/-! In every Polish system the affirmative columns for finite carrying tests are increasing analytic sets. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n m k t : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
variable {T : X → X} {x : X} {L : Set X} {u : P → X} {F : ℕ → Set P}
open MeasureTheory

variable [PolishSpace X] [PolishSpace P]

def tupleOK (T : X → X) (L : Set X) (u : P → X) (n : ℕ) :=
  {p : P × (Fin (n+1) → X) | (∀ i, p.2 i ∈ L) ∧ covering T (u p.1) p.2}

theorem tupleBorel (t : Continuous T) (l : IsOpen L) (v : Continuous u) (n : ℕ)
    [MeasurableSpace (P × (Fin (n+1) → X))] [BorelSpace (P × (Fin (n+1) → X))] :
    MeasurableSet (tupleOK T L u n) := by
  have b (i : Fin (n+1)) : Continuous (fun p : P × (Fin (n+1) → X) => p.2 i) :=
    (continuous_apply _).comp continuous_snd
  unfold tupleOK covering groupVisit
  refine bAnd (bAll fun i => (l.preimage (b i)).measurableSet) (bAll fun d => ?_)
  have a (i) := isOpen_of_mem_countableBasis (d i).property
  have o := isOpen_iUnion a
  refine bImp (bAll fun i => ((a i).preimage (b i)).measurableSet) (bOften fun r => ?_)
  exact bAnd (MeasurableSet.const _) (bAnd
    (o.preimage ((t.iterate r).comp (v.comp continuous_fst))).measurableSet
    (bAll fun i => (o.preimage ((t.iterate r).comp (b i))).measurableSet))

theorem bound (t : Continuous T) (l : IsOpen L) (v : Continuous u) (n : ℕ) :
    AnalyticSet {p | finiteTest T (u p) L n} := by
  letI : MeasurableSpace (P × (Fin (n+1) → X)) := borel _
  letI : BorelSpace (P × (Fin (n+1) → X)) := ⟨rfl⟩
  have e : {p | finiteTest T (u p) L n} = Prod.fst '' tupleOK T L u n := by
    ext p
    constructor
    · rintro ⟨y,a,b⟩
      exact ⟨(p,y),⟨fun i => a (mem_range_self i),(finite_basis _ _ _).mp b⟩,rfl⟩
    · rintro ⟨⟨p,y⟩,⟨a,b⟩,rfl⟩
      exact ⟨y,range_subset_iff.mpr a,(finite_basis _ _ _).mpr b⟩
  rw [e]
  exact (tupleBorel t l v n).analyticSet.image_of_continuous continuous_fst

def controlled (F : ℕ → Set P) := Monotone F ∧ ∀ n, AnalyticSet (F n)
def requested (T : X → X) (L D : Set X) (F : ℕ → Set P) :=
  ∃ f : P → X, Continuous f ∧ ∀ x, f x ∈ D ∧ ∀ n, finiteTest T (f x) L n ↔ x ∈ F n

theorem must_obey {D : Set X} (t : Continuous T) (l : IsOpen L) (a : requested T L D F) :
    controlled F := by
  obtain ⟨f,v,g⟩ := a
  constructor
  · intro n m h x p
    exact ((g x).2 m).mp (padTuple h (((g x).2 n).mpr p))
  · intro n
    have e : F n = {x | finiteTest T (f x) L n} := Set.ext fun x => ((g x).2 n).symm
    rw [e]
    exact bound t l v _
end
end Lens

#print axioms Lens.tupleBorel
#print axioms Lens.bound
#print axioms Lens.must_obey
