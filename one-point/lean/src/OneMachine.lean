import CantorOutputs
/-! For each compact metric source space there is one readout. The readout precedes all source dynamics, all starting positions, all allowed sets and all finite bounds. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}

def modelsAll (X : Type) [MetricSpace X] (c : Hue → X) :=
  Continuous c ∧ Surjective c ∧ Continuous (decoded c) ∧
  ∀ (P : Type) [TopologicalSpace P] [PolishSpace P] (j : P → Baire),
  Continuous j → Injective j → ∀ (T : P → X → X) (v : P → X), continuousFamily T → Continuous v →
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board ∧ u q ∈ strip) ∧
      labelledLists j u c (recordSets T v) ∧ ∀ q D,
        (Chorus.found nextBit (u q) (readTarget c D) ↔ Chorus.found (T q) (v q) D) ∧
        (∀ n, finiteTest nextBit (u q) (readTarget c D) n ↔ finiteTest (T q) (v q) D n) ∧
        (IsClopen D →
          (Diary nextBit (u q) (readTarget c D) ∈ central ↔ Diary (T q) (v q) D ∈ central))

theorem any_space (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] :
    ∃ c : Hue → X, modelsAll X c := by
  obtain ⟨c,h,e⟩ := maps_onto X
  exact ⟨c,h,e,decode_cont h,fun _ _ _ _ f w _ _ r a => one_reader f w h e r a⟩

theorem one_machine_for_all (H : Shade → Dates) (b : roomFor H) :
    ∃ τ : Layout, @together τ H ∧
      (∀ (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X],
        ∃ c : Hue → X, @modelsAll τ X _ c) := by
  obtain ⟨τ,q⟩ := universal_tape H b
  exact ⟨τ,q,fun X _ _ _ => @any_space τ X _ _ _⟩
end
end Lens

#print axioms Lens.any_space
#print axioms Lens.one_machine_for_all
