import Detours.BankLimit

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Fieldwork Collection
open Descent (costed D)

theorem outcome :
    ∃ d ≤ (264:ℝ), ∃ T : Trip frame P Q d,
    ∀ R : ℝ → ℝ, Subpower R →
    ∃ (f : Plane → ℝ) (G : ℕ → Plane → ℝ),
    Admissible f ∧ bestPass f = 400 ∧ Last.feasible f 400 ∧
    costed T f 400 ∧ (∀ δ > 0, D f δ ≤ d) ∧
    (∀ k, Admissible (G k) ∧ bestPass (G k) = 400 ∧ Last.same f (G k) ∧
      (∀ p, min (f p) 400 = min (G k p) 400) ∧
      (∀ a ≤ 400, Water.Detour.dry (G k) a = Water.Detour.dry f a) ∧
      (∀ a l, crosses f a l ↔ crosses (G k) a l) ∧
      (∀ t : ℝ, 400 ≤ G k (T.go t)) ∧ ¬ Last.feasible (G k) 400 ∧
      ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C*(1+|R δ|) < D (G k) δ) ∧
    (∀ m : ℕ, ∀ ε > 0, ∀ᶠ k in atTop, closeThrough m ε (G k) f) ∧
    (∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x) ∧
    (∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
      ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a) := by
  obtain ⟨d,hd,T,hT⟩ := standard
  refine ⟨d,hd,T,?_⟩
  intro R hR
  have ha := slow_schedule hR
  have hf := ok_hill ha fixed_slider
  have hp := pass_at (schedule R) fixed_slider
  obtain ⟨hw,hv⟩ := hT (schedule R)
  refine ⟨ref (schedule R),sample (schedule R),hf,hp,exact_ref _,hw,
    Descent.stays_bounded hf hp T hw,?_,fun m _ he => near_derivatives ha m he,line_fixed ha,?_⟩
  · intro k
    have hh := moving_slider (4*k)
    exact ⟨ok_hill ha hh,pass_at _ hh,shared ha fixed_slider hh,
      clipped _ fixed_slider hh,fun _ h => identical _ hh fixed_slider h,
      dry_table _ fixed_slider hh,hv _ hh,beyond hR _,steep hR _⟩
  intro ε he
  filter_upwards [near_heights (schedule R) he] with k hk
  exact ⟨hk.close he,fun _ ha => hk.water he ha⟩

end Bank
end Detours
