import Detours.DipInstruments

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral

open Collection Fieldwork

theorem agreed : ∃ f, Admissible f ∧ bestPass f = 400 ∧ Last.same f (Last.hill 0) ∧
    Last.feasible f 400 ∧ ∃ d ≤ (267:ℝ), ∃ T : Trip frame P Q d, costed T f 400 ∧
    (∀ δ > 0, D f δ ≤ d) ∧
    ∀ R : ℝ → ℝ, Subpower R → ∃ G : ℕ → Plane → ℝ,
      (∀ k, Admissible (G k) ∧ bestPass (G k) = 400 ∧ Last.same f (G k) ∧
        (∀ a l, crosses f a l ↔ crosses (G k) a l) ∧
        (∀ t : ℝ, 400 ≤ G k (T.go t)) ∧ ¬ Last.feasible (G k) 400 ∧
        ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C*(1+|R δ|) < D (G k) δ) ∧
      (∀ m : ℕ, ∀ ε > 0, ∀ᶠ k in atTop, closeThrough m ε (G k) f) ∧
      (∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x) ∧
      (∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
        ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a) := by
  have hw := works_sway one_slow
  obtain ⟨d,hd,T,hT,hr,ht⟩ := runner_short
  refine ⟨hills one,valid_land hw,summit_pass hw,Ridge.reference hw,ref_feasible,
    d,hd,T,hT,hr,?_⟩
  intro R hR
  refine ⟨family R,?_,fun m _ he => same_seam hR m he,same_line hR,?_⟩
  · intro k
    obtain ⟨ha,hp,hs,hc,h⟩ := two_readings hR k
    exact ⟨ha,hp,hs,hc,ht R k,unattained hR k,h⟩
  intro ε he
  filter_upwards [nearby_heights R he] with k hk
  exact ⟨hk.close he,fun _ ha => hk.water he ha⟩

theorem infer (f : Plane → ℝ) (G : ℕ → Plane → ℝ)
    (hx : ∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x)
    (hw : ∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
        ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a)
    (Ω S : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Machine S) (i : Ω → S)
    (hm : ∀ k, MeasurableSet (verdict M i (G k) false)) :
    μ (verdict M i f true) ≤ 1/2 ∨ ∀ᶠ k in atTop, μ (verdict M i (G k) false) < 1/2 := by
  have h : copies G f := by
    refine ⟨hx,?_⟩
    intro a ha
    filter_upwards [hw _ (abs_pos.mpr (sub_ne_zero.mpr ha))] with k hk
    exact hk.2 _ le_rfl
  rcases le_or_gt (μ (verdict M i f true)) (1/2) with hi|hi
  · exact Or.inl hi
  right
  obtain ⟨N,hN⟩ := same_seeds h hi
  filter_upwards [eventually_ge_atTop N] with k hk
  exact other_side (hm k)
    (hN.trans_le (measure_mono fun _ ht => mem_iInter₂.mp ht.2 k hk))

end Descent
end Detours
