import Predictions
import Mathlib.Tactic.Linarith
/-! Forecasts assign consistent probabilities to initial strings. Predict the more probable continuation. If every prediction fails, the mass falls by at least half at each step. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}

abbrev Forecast := Script → List Bool → ℝ
def consistentWeights (F : Forecast) :=
  (∀ u, Measurable (fun x => F x u)) ∧ (∀ x, F x [] = 1) ∧
  (∀ x u, 0 ≤ F x u) ∧ ∀ x u, F x (false::u) + F x (true::u) = F x u

def bet (F : Forecast) : Guess := fun x u => decide (F x (false::u) ≤ F x (true::u))
variable {F : Forecast}

theorem bet_borel (a : consistentWeights F) : legitimateGuess (bet F) := by
  intro u
  simp only [bet,decide_eq_true_eq]
  exact measurableSet_le (a.1 _) (a.1 _)

theorem half_loss (a : consistentWeights F) {b : Bool} {s : List Bool} (h : bet F x s ≠ b) :
    F x (b::s) ≤ F x s / 2 := by
  have t := a.2.2.2 x s
  cases b
  · have u : F x (false::s) ≤ F x (true::s) := by
      by_contra l
      exact h (decide_eq_false l)
    linarith
  · have u : ¬F x (false::s) ≤ F x (true::s) := fun v => h (decide_eq_true v)
    linarith

theorem lose_every_bet (a : consistentWeights F) (x : Script) (n : ℕ) :
    F x (history (foil (bet F) x) n) ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => rw [history,a.2.1,pow_zero]
  | succ n ih =>
    rw [history,pow_succ]
    have e := half_loss a (always_wrong (bet F) x n)
    linarith

theorem arbitrarily_small (a : consistentWeights F) (x : Script) {r : ℝ} (h : 0 < r) :
    ∃ n, F x (history (foil (bet F) x) n) < r := by
  obtain ⟨n,v⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1/2:ℝ) < 1)
  exact ⟨n,lt_of_le_of_lt (lose_every_bet a x n) v⟩
end
end Lens

#print axioms Lens.bet_borel
#print axioms Lens.half_loss
#print axioms Lens.lose_every_bet
#print axioms Lens.arbitrarily_small
