import Forest
/-! A sequential Borel predictor may use the input and all earlier correct digits. A Borel sequence that defeats it at every digit is still available. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}

abbrev Guess := Script → List Bool → Bool
def legitimateGuess (g : Guess) :=
  ∀ u, MeasurableSet {x | g x u = true}

def history (u : Word) : ℕ → List Bool
  | 0 => []
  | n+1 => (u n)::history u n

def past (g : Guess) (x : Script) : ℕ → List Bool
  | 0 => []
  | n+1 => (!(g x (past g x n)))::past g x n

def foil (g : Guess) (x : Script) : Word := fun n => !(g x (past g x n))

theorem true_history (g : Guess) (x : Script) (n : ℕ) :
    history (foil g x) n = past g x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,past,ih];rfl

theorem always_wrong (g : Guess) (x : Script) (n : ℕ) :
    g x (history (foil g x) n) ≠ foil g x n := by
  rw [true_history,foil]
  cases g x (past g x n) <;> decide

variable {g : Guess}
theorem past_borel (v : legitimateGuess g) (n : ℕ) (u : List Bool) :
    MeasurableSet {x | past g x n = u} := by
  induction n generalizing u with
  | zero => exact MeasurableSet.const ([] = u)
  | succ n ih =>
    cases u with
    | nil =>
      simp [past]
    | cons b u =>
      have e : {x | past g x (n+1) = b::u} = {x | past g x n = u ∧ (!(g x u)) = b} := by
        ext x
        simp only [past,List.cons.injEq,mem_setOf]
        exact ⟨fun h => ⟨h.2,by rw [←h.2];exact h.1⟩,fun h => ⟨by rw [h.1,h.2],h.1⟩⟩
      rw [e]
      apply bAnd (ih u)
      cases b
      · simpa using v u
      · have l := (v u).compl
        simpa [compl_setOf] using l

theorem foil_borel (v : legitimateGuess g) : byBits (foil g) := by
  intro n
  have e : {x | foil g x n = true} =
      {x | ∃ u : List Bool, past g x n = u ∧ ¬g x u = true} := by
    ext x
    simp [foil]
  rw [e]
  exact bEx fun u => bAnd (past_borel v _ _) (v u).compl
end
end Lens

#print axioms Lens.true_history
#print axioms Lens.always_wrong
#print axioms Lens.past_borel
#print axioms Lens.foil_borel
