import NoMargin
/-! A single Borel procedure on all binary records recovers the original bank throughout the error promise. Each individual estimate only reads a finite prefix. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {A B : Bank} {i j n k m a b : ℕ} {q : Address}
variable {R : Bank → Word} {x y u : Word} {v : Bool} {L : Address → ℕ → ℕ} {f s : ℕ → ℕ}


def restore (R : Bank → Word) (L : Address → ℕ → ℕ) (y : Word) : Bank :=
  fun i a b => decide (∃ k, ∀ n ≥ k, estimate R y (L (i,a,b) n) = true)

theorem mistake_cont (x : Word) (n : ℕ) : Continuous (fun y : Word => mistakes y x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have c : Continuous (fun b : Bool => if b = x n then (0:ℕ) else 1) :=
      continuous_of_discreteTopology
    convert ih.add (c.comp (continuous_apply n)) using 1
    funext y
    by_cases e : y n = x n <;> simp [mistakes,e]

theorem vote_cont (R : Bank → Word) (n : ℕ) : Continuous (fun y => estimate R y n) := by
  have d : Continuous (fun i : ℕ => decide (2*i<n)) := continuous_of_discreteTopology
  exact d.comp (mistake_cont _ _)

theorem restore_borel (R : Bank → Word) (L : Address → ℕ → ℕ) : Measurable (restore R L) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun a =>
    measurable_pi_lambda _ fun b => measurable_to_bool ?_
  have d : {y : Word | restore R L y i a b = true} =
      {y | ∃ k, ∀ n ≥ k, estimate R y (L (i,a,b) n) = true} := by
    ext y
    simp only [restore,mem_setOf_eq,decide_eq_true_iff]
  change MeasurableSet {y | restore R L y i a b = true}
  rw [d]
  refine bEx fun j => bAll fun n => bImp ?_ ?_
  · by_cases h : n ≥ j <;> simp [h]
  exact (isClosed_eq (vote_cont _ _) continuous_const).measurableSet

theorem restore_right (d : ∀ q, ∃ k, ∀ n ≥ k, estimate R y (L q n) = answerAt A q) :
    restore R L y = A := by
  funext i a b
  obtain ⟨k,u⟩ := d (i,a,b)
  have w : (∃ j, ∀ n ≥ j, estimate R y (L (i,a,b) n) = true) ↔ A i a b = true :=
    ⟨fun ⟨j,e⟩ => (u _ (le_max_left k j)).symm.trans (e _ (le_max_right k j)),
      fun e => ⟨k,fun n l => (u n l).trans e⟩⟩
  change decide (∃ j, ∀ n ≥ j, estimate R y (L (i,a,b) n) = true) = A i a b
  simp [w]

theorem recover_readings (f : ℕ → ℕ) :
    ∃ s, gapsAbove f s ∧ ∃ D : Word → Bank, Measurable D ∧
      ∀ A y, belowHalf y (fun n => rawAt A (s n)) → D y = A := by
  obtain ⟨s,h,_,L,_,c⟩ := arbitrarily_sparse f
  exact ⟨s,h,_,restore_borel (fun A n => rawAt A (s n)) L,
    fun A y u => restore_right (c A y u)⟩
end
end Lens

#print axioms Lens.mistake_cont
#print axioms Lens.vote_cont
#print axioms Lens.restore_borel
#print axioms Lens.restore_right
#print axioms Lens.recover_readings
