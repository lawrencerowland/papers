import AllOrders
import Applications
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

/- Orthogonality between "meets every set in positive density" and
   "contains one set up to a set of density zero". -/
def survives (A : Set ℕ) :=
  ∀ B : Set ℕ, ¬plentiful B → ∀ r : ℕ,
    ∃ y : Vec (r+1), fs (A \ B) y ∧ Injective (total y)

theorem survives_iff (s : Tower G) (v : allTests G ⊆ IPtests) :
    abundant A ↔ survives A := by
  constructor
  · exact fun q B b r => large_has (separating (robust q b r))
  intro h
  apply (criterion s v).mpr
  rintro D ⟨r,w⟩
  by_contra n
  obtain ⟨y,q,j⟩ := h _ n r
  obtain ⟨e,l,t⟩ := w y j
  exact (q e l).2 ⟨(q e l).1,t⟩

theorem dcPS_stable (s : Tower G) (u : compatible G)
    {Z : Set ℕ+} (p : Z ∈ Feedback.dcPS) (v : ¬plentiful B) (r : ℕ) :
    large (fun y : Vec (r+1) => fs (natural Z \ B) y ∧ Injective (total y)) :=
  separating (discard (finite_sums s (intersection_test u p r)) v)

theorem almost_preserves (s : Tower G) (u : compatible G)
    (h : C ∈ moduloZero IPtests) : posPart C ∈ Feedback.preserves Feedback.dcS := by
  rw [←Feedback.dual_crossed dcS_up,←Feedback.identify]
  intro Z p
  have t := strengthen s (intersection_test u p) h
  obtain ⟨y,b⟩ := large_has (first_dimension.mpr t)
  obtain ⟨⟨i,q,e⟩,v⟩ := one_sum.mp b
  refine ⟨i,?_,q⟩
  change (fun i : ℕ+ => i.val) i ∈ C
  rwa [e]

end FiniteSums

#print axioms FiniteSums.survives_iff
#print axioms FiniteSums.dcPS_stable
#print axioms FiniteSums.almost_preserves
