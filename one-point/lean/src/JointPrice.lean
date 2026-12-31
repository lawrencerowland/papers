import CompleteRecord
/-! A single specification for all compact restrictions, finite budgets and unrestricted success. A positive finite answer must already hold on at most that many allowed values. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}

def spread (y : ℕ → X) := closure (range y)
def cycleIndex (n i : ℕ) : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩
def cyclical (x : Fin (n+1) → X) : ℕ → X := x ∘ cycleIndex n

theorem cycle_all (n : ℕ) : Surjective (cycleIndex n) :=
  fun i => ⟨i.val,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

theorem cycles [T1Space X] (x : Fin (n+1) → X) : spread (cyclical x) = range x := by
  rw [spread,cyclical,(cycle_all n).range_comp,(finite_range _).isClosed.closure_eq]

def jointLaw (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) :=
  AnalyticSet S ∧ (∀ p y, spread y = univ → (p,y) ∈ S) ∧
  (∀ p y z, spread y ⊆ spread z → (p,y) ∈ S → (p,z) ∈ S) ∧ Monotone F ∧
  ∀ n, AnalyticSet (F n) ∧ F n ⊆ S ∧ ∀ p y,
    (p,y) ∈ F n ↔ ∃ x : Fin (n+1) → X, range x ⊆ spread y ∧ (p,cyclical x) ∈ F n

def asksTogether (T : Y → Y) (v : P → Y) (O : Set X → Set Y)
    (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) :=
  ∀ p y, (Chorus.found T (v p) (O (spread y)) ↔ (p,y) ∈ S) ∧
    ∀ n, finiteTest T (v p) (O (spread y)) n ↔ (p,y) ∈ F n

def colourTest (L : Set Y) (c : Y → X) (D : Set X) := L ∩ c ⁻¹' D

theorem finite_rule [T1Space X] (a : asksTogether T v (colourTest L c) S F) (p : P) (y : ℕ → X)
    (n : ℕ) : (p,y) ∈ F n ↔ ∃ x : Fin (n+1) → X, range x ⊆ spread y ∧ (p,cyclical x) ∈ F n := by
  rw [←(a p y).2 n]
  constructor
  · rintro ⟨z,b,m⟩
    refine ⟨c ∘ z,range_subset_iff.mpr fun i => (b (mem_range_self i)).2,
      ((a _ _).2 n).mp ⟨z,?_,m⟩⟩
    rw [cycles]
    rintro _ ⟨i,rfl⟩
    exact ⟨(b (mem_range_self i)).1,mem_range_self i⟩
  · rintro ⟨x,b,l⟩
    obtain ⟨z,k,m⟩ := ((a _ _).2 n).mpr l
    rw [cycles] at k
    exact ⟨z,fun _ d => ⟨(k d).1,b (k d).2⟩,m⟩
end
end Lens

#print axioms Lens.cycle_all
#print axioms Lens.cycles
#print axioms Lens.finite_rule
