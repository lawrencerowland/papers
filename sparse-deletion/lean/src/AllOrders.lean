import Seed
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X} {f g : X → ℝ}

variable {G : Tests}

variable {H : Set (Set ℕ)}

def everywhere (G : Tests) (A : Set ℕ) := ∀ r, rich G r A
def abundant (A : Set ℕ) := ∀ r, systems A (r+1)
def inEach (H : Set (Set ℕ)) (A : Set ℕ) := ∀ D ∈ H, plentiful (A ∩ D)
def IPtests := {C : Set ℕ | ∃ r, hits C (r+1)}
def allTests (G : Tests) := {D | ∃ r, D ∈ G r}
def moduloZero (H : Set (Set ℕ)) := {C | ∃ D ∈ H, ¬plentiful (D \ C)}

theorem everywhere_iff (G : Tests) (A : Set ℕ) :
    everywhere G A ↔ inEach (allTests G) A := by
  constructor
  · rintro p D ⟨r,d⟩
    exact p r D d
  exact fun h r D d => h _ ⟨r,d⟩

theorem consequence (s : Tower G) (p : everywhere G A) : abundant A :=
  fun _ => finite_sums s (p _)

theorem robust (p : abundant A) (v : ¬plentiful B) : abundant (A \ B) :=
  fun _ => discard (p _) v

theorem inTests (p : abundant A) : inEach IPtests A := by
  rintro D ⟨r,h⟩
  exact dense_hit (p r) h

theorem all_orders (s : Tower G) (v : allTests G ⊆ IPtests) :
    abundant A ↔ everywhere G A := by
  constructor
  · exact fun p r D d => inTests p D (v ⟨r,d⟩)
  exact consequence s

theorem criterion (s : Tower G) (v : allTests G ⊆ IPtests) :
    abundant A ↔ inEach IPtests A :=
  ⟨inTests,fun p => (all_orders s v).mpr fun r _ d => p _ (v ⟨r,d⟩)⟩

theorem almost_iff : C ∈ moduloZero H ↔ ¬inEach H Cᶜ := by
  constructor
  · rintro ⟨D,d,t⟩ h
    exact t (enlarge (h _ d) fun _ v => ⟨v.2,v.1⟩)
  intro a
  by_contra b
  apply a
  intro D d
  have e : plentiful (D \ C) := Classical.byContradiction fun t => b ⟨D,d,t⟩
  exact enlarge e (fun _ v => ⟨v.2,v.1⟩)

theorem modulo_eq (s : Tower G) (v : allTests G ⊆ IPtests) :
    moduloZero IPtests = moduloZero (allTests G) := by
  ext C
  rw [almost_iff,almost_iff,← everywhere_iff,← all_orders s v,← criterion s v]

theorem strengthen (s : Tower G)
    (p : everywhere G A) (w : C ∈ moduloZero IPtests) : plentiful (A ∩ C) := by
  obtain ⟨D,d,h⟩ := w
  have u := inTests (robust (consequence s p) h) D d
  apply enlarge u
  exact fun _ t => ⟨t.1.1,Classical.byContradiction (fun n => t.1.2 ⟨t.2,n⟩)⟩

end FiniteSums

#print axioms FiniteSums.everywhere_iff
#print axioms FiniteSums.consequence
#print axioms FiniteSums.robust
#print axioms FiniteSums.inTests
#print axioms FiniteSums.all_orders
#print axioms FiniteSums.criterion
#print axioms FiniteSums.almost_iff
#print axioms FiniteSums.modulo_eq
#print axioms FiniteSums.strengthen
