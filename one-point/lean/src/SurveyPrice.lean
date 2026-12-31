import ObservedPaths
/-! A yes and a no with the same almost sure answers for a randomised procedure. Their two success probabilities sum to one. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}
variable {Ω : Type} [MeasurableSpace Ω] {A : Type} {Z : Set Tape}
variable {Q : ℕ → Ω → Tape} {R : Ω → Set Tape → A}

theorem opposite_answers {B : Type} {U V : B} {D : Ω → B → Bool}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : MeasurableSet {s | D s U = true})
    (a : ∀ᵐ s ∂μ, D s U = D s V) :
    μ {s | D s U = true} + μ {s | D s V = false} = 1 ∧
    (μ {s | D s U = true} ≤ 1/2 ∨ μ {s | D s V = false} ≤ 1/2) := by
  have l : μ {s | D s V = false} = μ {s | D s U = true}ᶜ := by
    apply measure_congr
    apply a.mono
    intro s h
    apply propext
    change D s V = false ↔ ¬ D s U = true
    rw [h]
    cases D s V <;> simp
  have v := prob_add_prob_compl (μ:=μ) k
  rw [l]
  refine ⟨v,or_iff_not_imp_left.mpr fun b => ?_⟩
  by_contra e
  have p := ENNReal.add_lt_add (lt_of_not_ge b) (lt_of_not_ge e)
  rw [ENNReal.add_halves,v] at p
  exact (lt_irrefl _ p)

theorem survey_price {D : Ω → Set Tape → Bool}
    (h : singleExperiment x r z) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ∀ i, Measurable (Q i)) (f : followsAnswers (dialTarget r z) Q D)
    (k : ∀ V, MeasurableSet {s | D s V = true}) :
    ∃ b v w, compactEntry nextBit x (secondTarget b r z v) ∧
      ¬ compactEntry nextBit x (secondTarget b r z w) ∧
      (∀ᵐ s ∂μ, D s (secondTarget b r z v) = D s (secondTarget b r z w)) ∧
      μ {s | D s (secondTarget b r z v) = true} + μ {s | D s (secondTarget b r z w) = false} = 1 ∧
      (μ {s | D s (secondTarget b r z v) = true} ≤ 1/2 ∨
        μ {s | D s (secondTarget b r z w) = false} ≤ 1/2) := by
  obtain ⟨b,t⟩ := blind_path μ m f
  obtain ⟨v,w,a,j⟩ := both_settings h b
  have l := t.mono fun s u => (u v).trans (u w).symm
  exact ⟨b,v,w,a,j,l,opposite_answers μ (k _) l⟩
end
end Lens

#print axioms Lens.opposite_answers
#print axioms Lens.survey_price
