import Detours.Instruments

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {ε : ℝ}

/-- No prescribed order of divergence is needed for failure of a survey list. -/
theorem slow_escape (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (A : ℕ → Set ℝ) (hA : ∀ i, retained (A i))
    (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop) (he : 0 < ε) :
    ∃ h, Relabel h ∧ (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t - t| < ε) ∧
      Admissible (h ∘ Last.raw 1) ∧ bestPass (h ∘ Last.raw 1) = 400 ∧
      (∀ t d, crosses (h ∘ Last.raw 1) (h t) d ↔ crosses (Last.raw 1) t d) ∧
      400 ∉ floors (h ∘ Last.raw 1) ∧ ContinuousOn (L (h ∘ Last.raw 1)) (Ioi 0) ∧
      Tendsto (L (h ∘ Last.raw 1)) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ => L (h ∘ Last.raw 1) δ / B δ) (𝓝[>] 0) (𝓝 0) ∧
      losesOn μ A (h ∘ Last.raw 1) := by
  obtain ⟨hf,hp,hx⟩ := Jump.witness
  obtain ⟨h,H,ho,hd,hg,hq,hb,_,hs,ha⟩ := under_limit μ A hA B hB hf hp hx he
  have hn : 400 ∉ floors (h ∘ Last.raw 1) := by
    rw [← H.pass]
    exact fun h' => Last.no_crossing one_ne_zero ((H.walk _ 400).mp h')
  exact ⟨h,H,ho,hd,hg,hq,hb,hn,continuous_length hg hq (H.respond (from_raw 1)),
    no_route_rise hg hq hn,hs,ha⟩

end Collection
end Detours
