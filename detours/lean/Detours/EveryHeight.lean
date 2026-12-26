import Detours.Continuity

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

/-- A continuous distance curve defeats any prescribed countable list,
with arbitrarily little change to a single explicit winding hill. -/
theorem every_height_on (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (S : ℕ → Set ℝ) (hS : ∀ i, retained (S i)) {ε : ℝ} (he : 0 < ε) :
    ContinuousOn (L (Last.raw 1)) (Ioi 0) ∧
    ∃ h, Relabel h ∧ (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t - t| < ε) ∧
      Admissible (h ∘ Last.raw 1) ∧ bestPass (h ∘ Last.raw 1) = 400 ∧
      (∀ t d, crosses (h ∘ Last.raw 1) (h t) d ↔ crosses (Last.raw 1) t d) ∧
      400 ∉ floors (h ∘ Last.raw 1) ∧ ContinuousOn (L (h ∘ Last.raw 1)) (Ioi 0) ∧
      losesOn μ S (h ∘ Last.raw 1) := by
  obtain ⟨hf,hp,hx⟩ := witness
  obtain ⟨h,H,ho,hd,hg,hq,hb,_,ha⟩ := relabelling_on μ S hS hf hp hx he
  have hr := from_raw 1
  refine ⟨continuous_length hf hp hr,h,H,ho,hd,hg,hq,hb,?_,
    continuous_length hg hq (H.respond hr),ha⟩
  rw [← H.pass]
  exact fun h' => Last.no_crossing one_ne_zero ((H.walk _ 400).mp h')

theorem every_height (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {ε : ℝ} (he : 0 < ε) :
    ContinuousOn (L (Last.raw 1)) (Ioi 0) ∧
    ∃ h, Relabel h ∧ (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t - t| < ε) ∧
      Admissible (h ∘ Last.raw 1) ∧ bestPass (h ∘ Last.raw 1) = 400 ∧
      (∀ t d, crosses (h ∘ Last.raw 1) (h t) d ↔ crosses (Last.raw 1) t d) ∧
      400 ∉ floors (h ∘ Last.raw 1) ∧ ContinuousOn (L (h ∘ Last.raw 1)) (Ioi 0) ∧
      escapes μ (h ∘ Last.raw 1) := by
  obtain ⟨hr,h,H,ho,hd,hg,hq,hb,hn,hm,ha⟩ := every_height_on μ (fun _ => univ) keep_all he
  exact ⟨hr,h,H,ho,hd,hg,hq,hb,hn,hm,outside_coverage ha⟩

end Jump
end Detours
