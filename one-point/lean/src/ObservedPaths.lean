import FixedExperiment
/-! A survey can choose its next query from earlier reports. Only the countable list of queries on the regular reference transcript needs to be measurable. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}
variable {Ω : Type} [MeasurableSpace Ω] {A : Type} {Z : Set Tape}
variable {Q : ℕ → Ω → Tape} {R : Ω → Set Tape → A}

def seesSame (U V : Set Tape) (y : Tape) :=
  ∀ t : ℕ, nextBit^[t] y ∈ U ↔ nextBit^[t] y ∈ V

def followsAnswers (Z : Set Tape) (Q : ℕ → Ω → Tape) (R : Ω → Set Tape → A) :=
  ∀ s V, (∀ i, seesSame Z V (Q i s)) → R s V = R s Z

theorem avoids_moving (b : Word) (r : ℕ → ℕ) (z w : Hue) (a : y ∉ watchList b) :
    seesSame (dialTarget r z) (secondTarget b r z w) y := by
  intro t
  refine ⟨fun u => ⟨u,Or.inl ?_⟩,And.left⟩
  exact fun d => a (mem_iUnion.mpr ⟨t,d.2.2.2⟩)

theorem survey_null (μ : Measure Ω) [IsFiniteMeasure μ] (m : ∀ i, Measurable (Q i)) :
    ∃ b, ∀ᵐ s ∂μ, ∀ i, Q i s ∉ watchList b := by
  let ν : ℕ → Measure Tape := fun i => μ.map (Q i)
  haveI f (i : ℕ) : IsFiniteMeasure (ν i) := by
    dsimp [ν]
    infer_instance
  obtain ⟨b,d,_⟩ := unobserved ν ∅ countable_empty
  have g : MeasurableSet (watchList b) := MeasurableSet.iUnion fun t =>
    ((appointment_closed b).preimage (continuous_next.iterate t)).measurableSet
  refine ⟨b,ae_all_iff.mpr fun i => ae_iff.mpr ?_⟩
  have k := d i
  dsimp [ν] at k
  rw [Measure.map_apply (m i) g] at k
  exact measure_mono_null (fun _ u => not_not.mp u) k

theorem blind_path (μ : Measure Ω) [IsFiniteMeasure μ] (m : ∀ i, Measurable (Q i))
    (h : followsAnswers (dialTarget r z) Q R) :
    ∃ b, ∀ᵐ s ∂μ, ∀ w, R s (secondTarget b r z w) = R s (dialTarget r z) := by
  obtain ⟨b,e⟩ := survey_null μ m
  exact ⟨b,e.mono fun s f w => h s _ fun i => avoids_moving _ _ _ _ (f i)⟩

theorem both_settings (h : singleExperiment x r z) (b : Word) :
    ∃ v w, compactEntry nextBit x (secondTarget b r z v) ∧
      ¬ compactEntry nextBit x (secondTarget b r z w) := by
  obtain ⟨f,_,_,a⟩ := rewire h (continuous_id (X:=Baire)) injective_id isClosed_univ.analyticSet
  obtain ⟨g,_,_,d⟩ := rewire h (continuous_id (X:=Baire)) injective_id isClosed_empty.analyticSet
  let q : Baire := fun _ => 0
  exact ⟨f q,g q,(a b q).mpr (mem_univ _),fun e => (d b q).mp e⟩
end
end Lens

#print axioms Lens.avoids_moving
#print axioms Lens.survey_null
#print axioms Lens.blind_path
#print axioms Lens.both_settings
