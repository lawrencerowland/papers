import EveryColour
/-! A constant continuous choice of the full comparison set works on the whole panel. The obstruction to reducing it to a proper set of colours is sharp. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}
variable [Layout] {f : Script → Tape}

theorem matching (w : fixedFamily f) :
    ∃ K ⊆ torch, screen '' K = univ ∧ ∀ x, Chorus.carries nextBit (f x) K := by
  obtain ⟨g,_,l,d,h⟩ := common_section
  refine ⟨_,d,eq_univ_of_forall fun z => ⟨_,mem_range_self _,l z⟩,fun x => ?_⟩
  obtain ⟨A,e⟩ := (w.2.1 x).1
  rw [←e]
  exact h A

theorem no_small_menu :
    ∃ f : Script → Tape, Continuous f ∧
      (∀ x, f x ∈ strip ∧ ∃ y ∈ torch, Chorus.carries nextBit (f x) {y}) ∧
      (∃ K ⊆ torch, screen '' K = univ ∧ ∀ x, Chorus.carries nextBit (f x) K) ∧
      (∀ M : Reports, transparentReports M →
        (∀ i x, IsClosed (M i x) ∧ available nextBit torch screen (f x) (M i x)) →
        ∀ z, ∃ x, compulsory (f x) z ∧ ∀ i, M i x = univ) ∧
      (∀ F : Forecast, consistentWeights F →
        ∃ x b, compulsory (f x) (paintWord b) ∧ (∀ n, F x (history b n) ≤ (1/2:ℝ)^n) ∧
          ∀ r : ℝ, 0 < r → ∃ n, F x (history b n) < r) := by
  obtain ⟨f,w⟩ := forecast_family
  exact ⟨f,w.1,fun x => ⟨(w.2.1 x).2,always_one w x⟩,matching w,
    fun _ => all_even_given w,fun _ => zero_probability w⟩
end
end Lens

#print axioms Lens.matching
#print axioms Lens.no_small_menu
