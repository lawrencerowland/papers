import HardOnTape
/-! Sharp decision obstruction in one binary subshift. Every intermediate test is analytic-hard. The two endpoints are analytic-complete. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]
variable {R : Set (P × Hue)} {z : Hue}

def hard (B : Set Word) :=
  ∀ E : Set Baire, AnalyticSet E → ∃ f : Baire → Word, Continuous f ∧ ∀ x, f x ∈ B ↔ x ∈ E

theorem sandwich {B : Set Word} (o : IsClopen D) (v : D.Nonempty) (r : D ≠ univ)
    (u : inStrip (oneOf D) ⊆ B) (b : B ⊆ inStrip (centralOf D)) : hard B := by
  intro E a
  obtain ⟨z,d⟩ := v
  obtain ⟨f,c,g⟩ := extremes continuous_id injective_id a z
  refine ⟨_,continuous_subtype_val.comp c,fun x => ?_⟩
  obtain ⟨_,q,l,e⟩ := g x
  constructor
  · exact fun y => by_contra fun t => impossible o r (e t) ((faithful q).mp (b y))
  · exact fun y => u ((faithful q).mpr (chosen d (l y)))

theorem no_borel_gap {B : Set Word} (o : IsClopen D) (v : D.Nonempty) (r : D ≠ univ)
    (u : inStrip (oneOf D) ⊆ B) (b : B ⊆ inStrip (centralOf D)) :
    ¬MeasurableSet B := fun h => not_borel ⟨h.analyticSet,sandwich o v r u b⟩ h

theorem both_complete (o : IsClopen D) (v : D.Nonempty) (r : D ≠ univ) :
    AnalyticComplete (inStrip (oneOf D)) ∧ AnalyticComplete (inStrip (centralOf D)) := by
  have e : inStrip (oneOf D) ⊆ inStrip (centralOf D) := by
    rintro _ ⟨x,b,rfl,h⟩
    exact (faithful b).mpr (one_gives o.2 h)
  exact ⟨⟨upper_one o,sandwich o v r Subset.rfl e⟩,
    ⟨upper_central o,sandwich o v r e Subset.rfl⟩⟩

theorem complete_without_screen : AnalyticComplete (inStrip (oneOf univ)) := by
  refine ⟨upper_one isClopen_univ,fun E a => ?_⟩
  obtain ⟨f,c,g⟩ := extremes continuous_id injective_id a 0
  refine ⟨_,continuous_subtype_val.comp c,fun x => ?_⟩
  obtain ⟨_,q,l,e⟩ := g x
  rw [comp_apply,faithful q,oneOf,screened,preimage_univ,inter_univ]
  exact ⟨fun y => by_contra fun t => full_precludes (e t) y,fun y => one_works (l y)⟩
end
end Lens

#print axioms Lens.sandwich
#print axioms Lens.no_borel_gap
#print axioms Lens.both_complete
#print axioms Lens.complete_without_screen
