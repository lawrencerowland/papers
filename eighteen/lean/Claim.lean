import Answer

/-! Expected types. Reader.lean states the question using only Mathlib.
The replay script tests alterations on a separate copy. -/
namespace Review
open CoinQuestion Eighteen.Line MeasureTheory

theorem duration (d : Bool) (k : ℕ) : request d k ↔ 18 ≤ k := answer d k  -- TEST 18 ≤ k => 17 ≤ k

theorem rejects (d : Bool) : ¬ request d 17 :=  -- TEST d 17 => d 18
  (show ¬ request d 17 from mt (answer d 17).mp (by decide))

theorem realises (d : Bool) : request d 18 :=  -- TEST d 18 => d 17
  (answer d 18).mpr le_rfl

theorem complete (d : Bool) (k : ℕ) :
    (∃ μ : Measure (ℤ → Bool × Bool), IsProbabilityMeasure μ ∧
     (∀ t : ℤ, μ.map (fun x i => x (i+t)) = μ) ∧
     (∀ (i : ℤ) (E : Set History), MeasurableSet[before i] E → ∀ z : Bool,  -- TEST before i => before (i+1)
       μ (E ∩ {x | (x i).2 = z}) = ENNReal.ofReal (chance (!d) z) * μ E) ∧  -- TEST .2 = z => .1 = z
     iid μ Prod.fst d ∧ iid μ Prod.snd (!d) ∧  -- TEST Prod.snd (!d) => Prod.snd d
     (∀ᵐ x ∂μ, ∀ t : ℤ, ∃ s : ℤ, t ≤ s ∧ s+2 < t+k ∧  -- TEST < t+k => ≤ t+k
       (x s).1 = (x s).2 ∧ (x (s+1)).1 = (x (s+1)).2 ∧
       (x (s+2)).1 = (x (s+2)).2)) ↔ 18 ≤ k :=  -- TEST (x (s+2)).1 => (x (s+3)).1
  answer d k

end Review
