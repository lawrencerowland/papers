import SurveyPrice
/-! Each query can return time zero, the entire future and every knob position at once. A single full-measure event hides every reindexing, while entry can still be any analytic set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}
variable {Ω : Type} [MeasurableSpace Ω] {A : Type} {Z : Set Tape}
variable {Q : ℕ → Ω → Tape} {R : Ω → Set Tape → A}

def usesReports {P : Type} (U : Set Tape) (Q : ℕ → Ω → Tape)
    (D : Ω → (P → Set Tape) → A) :=
  ∀ s V, (∀ i p, seesSame U (V p) (Q i s)) → D s V = D s (fun _ => U)

theorem all_settings_survey {P : Type} [TopologicalSpace P] {j : P → Baire}
    {R : Ω → (P → Set Tape) → A}
    (h : singleExperiment x r z) (v : Continuous j) (e : Injective j)
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ∀ i, Measurable (Q i))
    (a : usesReports (dialTarget r z) Q R) :
    ∃ b, (∀ᵐ s ∂μ, ∀ f : P → Hue,
      (∀ i p, seesSame (dialTarget r z) (secondTarget b r z (f p)) (Q i s)) ∧
      R s (secondTarget b r z ∘ f) = R s (fun _ => dialTarget r z)) ∧
    (∀ D : Set P, AnalyticSet D → ∃ f : P → Hue, Continuous f ∧ Injective f ∧
      ∀ p, compactEntry nextBit x (secondTarget b r z (f p)) ↔ p ∈ D) := by
  obtain ⟨b,k⟩ := survey_null μ m
  refine ⟨b,k.mono fun s l f => ?_,?_⟩
  · have q (i p) := avoids_moving b r z (f p) (l i)
    exact ⟨q,a s _ q⟩
  intro D u
  obtain ⟨f,p,w,d⟩ := rewire h v e u
  exact ⟨f,p,w,d b⟩

theorem whole_family {P : Type} [TopologicalSpace P] [PolishSpace P] [Nonempty P] {j : P → Baire}
    {R : Ω → (P → Set Tape) → Bool}
    (h : singleExperiment x r z) (v : Continuous j) (e : Injective j)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ∀ i, Measurable (Q i))
    (a : usesReports (dialTarget r z) Q R) (k : ∀ V, MeasurableSet {s | R s V = true}) :
    ∃ (b : Word) (f g : P → Hue), Continuous f ∧ Injective f ∧ Continuous g ∧ Injective g ∧
      (∀ p, compactEntry nextBit x (secondTarget b r z (f p))) ∧
      (∀ p, ¬ compactEntry nextBit x (secondTarget b r z (g p))) ∧
      (∀ᵐ s ∂μ, R s (secondTarget b r z ∘ f) = R s (secondTarget b r z ∘ g)) ∧
      μ {s | R s (secondTarget b r z ∘ f) = true} +
        μ {s | R s (secondTarget b r z ∘ g) = false} = 1 ∧
      (μ {s | R s (secondTarget b r z ∘ f) = true} ≤ 1/2 ∨
        μ {s | R s (secondTarget b r z ∘ g) = false} ≤ 1/2) := by
  obtain ⟨b,l,d⟩ := all_settings_survey h v e μ m a
  obtain ⟨f,o,i,p⟩ := d univ isClosed_univ.analyticSet
  obtain ⟨g,u,w,q⟩ := d ∅ isClosed_empty.analyticSet
  have r' := l.mono fun s t => (t f).2.trans (t g).2.symm
  exact ⟨b,f,g,o,i,u,w,fun t => (p t).mpr (mem_univ _),fun t z => (q t).mp z,r',
    opposite_answers (D:=R) μ (k _) r'⟩
end
end Lens

#print axioms Lens.all_settings_survey
#print axioms Lens.whole_family
