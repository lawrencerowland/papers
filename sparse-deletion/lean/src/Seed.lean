import Grow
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

abbrev Tests := ℕ → Set (Set ℕ)
variable {G : Tests}

/- Analytic assumptions for a set of positive upper Banach density.
   The witness for X can live in Type 0 (a binary subshift).
   There are no hypotheses about finite sums in this declaration. -/
structure Input (G : Tests) (A : Set ℕ) (r : ℕ) where
  space : Type
  [ms : MeasurableSpace space]
  μ : Measure space
  [prob : IsProbabilityMeasure μ]
  T : space → space
  s : MeasurePreserving T μ μ
  f : space → ℝ
  w : Word A T f
  norms : HK μ T
  g : space → ℝ
  nice : posObs g
  pos : 0 < ∫ x, g x ∂μ
  orth : norms.u r (fun x => f x - g x) = 0
  marks : stages (G r) μ T g

attribute [instance] Input.ms Input.prob

theorem Input.grow (w : Input G A r) (q : ∀ D ∈ G r, systems (A ∩ D) r) :
    systems A (r+1) :=
  FiniteSums.grow w.marks w.s w.w w.nice w.pos w.norms w.orth q

structure Tower (G : Tests) : Prop where
  all : ∀ r, univ ∈ G r
  lift : ∀ r, G r ⊆ G (r+1)
  inter : ∀ r, ∀ D ∈ G r, ∀ C ∈ G r, D ∩ C ∈ G r
  input : ∀ A, plentiful A → ∀ r : ℕ, 0 < r → Nonempty (Input G A r)

def rich (G : Tests) (r : ℕ) (A : Set ℕ) := ∀ D ∈ G r, plentiful (A ∩ D)

theorem rich.full (s : Tower G) (p : rich G r A) : plentiful A := by
  simpa only [inter_univ] using p univ (s.all r)

theorem rich.restrict (s : Tower G) (p : rich G (r+1) A) (d : D ∈ G (r+1)) :
    rich G r (A ∩ D) := by
  intro C c
  rw [inter_assoc]
  exact p _ (s.inter _ D d C (s.lift _ c))

/- The fixed-order implication. -/
theorem finite_sums (s : Tower G) (p : rich G r A) : systems A (r+1) := by
  induction r generalizing A with
  | zero => exact first_dimension.mpr (p.full s)
  | succ r ih =>
    obtain ⟨w⟩ := s.input A (p.full s) (r+1) (Nat.succ_pos r)
    exact w.grow fun D d => ih (p.restrict s d)

theorem many_distinct (s : Tower G) (p : rich G r A) :
    large (fun y : Vec (r+1) => fs A y ∧ Injective (total y)) :=
  separating (finite_sums s p)

/- One D independent of every interval sequence. -/
theorem one_set (s : Tower G) (p : hits C (r+1)) :
    ∃ D ∈ G r, ¬plentiful (D \ C) := by
  by_contra! h
  have d : rich G r Cᶜ := by
    intro D u
    exact enlarge (h D u) fun _ t => ⟨t.2,t.1⟩
  obtain ⟨y,w,i⟩ := large_has (many_distinct s d)
  obtain ⟨e,n,t⟩ := p y i
  exact w e n t

end FiniteSums

#print axioms FiniteSums.Input.grow
#print axioms FiniteSums.rich.full
#print axioms FiniteSums.rich.restrict
#print axioms FiniteSums.finite_sums
#print axioms FiniteSums.many_distinct
#print axioms FiniteSums.one_set
