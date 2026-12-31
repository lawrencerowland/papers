import SinglePrices
import MetricDisplay
import ExceptionalPatch
/-! For the dial, compact resolution is possible for all questions together but a metrizable one is possible for exactly countable subfamilies. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout]


theorem count_dial {O : Hue → Set Tape} (v : sameEvidence O) (w : allDials O)
    {ι : Type} (j : ι → Hue) :
    admitsMetricDisplay nextBit (O ∘ j) ↔ (range j).Countable := by
  haveI : Nonempty Tape := ⟨beginTape (fun _ _ _ => false)⟩
  have inj : Injective (fun z => closure (O z)) := by
    intro z y e
    apply dial_inj w
    exact (v.2.1 z).2.2.symm.trans ((congrArg interior e).trans (v.2.1 y).2.2)
  rw [metric_display (D:=O ∘ j) continuous_next tape_minimal (fun i => (v.2.1 (j i)).2.1)]
  refine ⟨fun c => (c.preimage inj).mono ?_,fun h =>
    (h.image (fun z => closure (O z))).mono ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact mem_range_self i
  · rintro _ ⟨i,rfl⟩
    exact mem_image_of_mem _ (mem_range_self _)

theorem all_dials_nonmetric {O : Hue → Set Tape} (v : sameEvidence O) (w : allDials O) :
    ¬ admitsMetricDisplay nextBit O := by
  intro h
  have a := (count_dial v w id).mp h
  obtain ⟨b,p⟩ := beyond_countable (a.preimage paint_inj)
  exact p (mem_range_self (f:=id) (paintWord b))

theorem occasional_metric {ι X : Type} [TopologicalSpace X] {f : Tape → X}
    (v : Continuous f) (b : Word) {D : ι → Set X} (o : ∀ i, IsOpen (D i)) :
    admitsMetricDisplay nextBit (fun i => occasional b f (D i)) := by
  haveI : Nonempty Tape := ⟨beginTape (fun _ _ _ => false)⟩
  rw [metric_display continuous_next tape_minimal (fun i => (occasional_open v b _).2 (o i))]
  apply (countable_singleton torch).mono
  rintro _ ⟨i,rfl⟩
  exact (occasional_open v b _).1
end
end Lens

#print axioms Lens.count_dial
#print axioms Lens.all_dials_nonmetric
#print axioms Lens.occasional_metric
