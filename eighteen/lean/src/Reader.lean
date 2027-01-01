import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Algebra.BigOperators.Group.List

/-! A separate formulation in the original coordinates, with
calendar times for the start and end of the run. -/
namespace CoinQuestion
open MeasureTheory MeasurableSpace
noncomputable section

abbrev History := ℤ → Bool × Bool

def before (i : ℤ) : MeasurableSpace History :=
  ⨆ j : ℤ, ⨆ _ : j < i, MeasurableSpace.comap (fun x : History => x j) inferInstance

def chance (high b : Bool) : ℝ := if b = high then 3/4 else 1/4

def iid (μ : Measure History) (side : Bool × Bool → Bool) (high : Bool) :=
  ∀ (i : ℤ) (bs : List Bool),
    μ {x | (List.range bs.length).map (fun r : ℕ => side (x (i - r))) = bs} =
      ENNReal.ofReal (bs.map (chance high)).prod

def threeAt (x : History) (s : ℤ) :=
  (x s).1 = (x s).2 ∧ (x (s+1)).1 = (x (s+1)).2 ∧ (x (s+2)).1 = (x (s+2)).2

def request (highOutput : Bool) (k : ℕ) :=
  ∃ μ : Measure History, IsProbabilityMeasure μ ∧
    (∀ t : ℤ, μ.map (fun x i => x (i+t)) = μ) ∧
    (∀ (i : ℤ) (E : Set History), MeasurableSet[before i] E → ∀ z : Bool,
      μ (E ∩ {x | (x i).2 = z}) = ENNReal.ofReal (chance (!highOutput) z) * μ E) ∧
    iid μ Prod.fst highOutput ∧ iid μ Prod.snd (!highOutput) ∧
    (∀ᵐ x ∂μ, ∀ t : ℤ, ∃ s : ℤ, t ≤ s ∧ s+2 < t+k ∧ threeAt x s)

end
end CoinQuestion
