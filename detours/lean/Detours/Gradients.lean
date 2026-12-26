import Detours.TailStrip

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Ridge
variable {F : Plan} {ε : ℝ} {k : ℕ}

def later (F : Plan) (k : ℕ) := mountain (increments (late k F))

theorem later_smooth (hs : slowCount F) (k : ℕ) : ContDiff ℝ ∞ (later F k) :=
  (valid_land (built (absorb (late_slow hs k)))).smooth

theorem eventually_close (hm : Monotone F) (hs : slowCount F) (m : ℕ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, closeThrough m ε (later F k) (Last.hill 0) := by
  have hh := (valid_land (built (absorb hs))).smooth
  have hr := (Last.outcome 0).1.smooth
  obtain ⟨a,ha,hu⟩ := thin_strip hh hr (fun q h => rests (increments F) q h.le) he m
  filter_upwards [eventually_ge_atTop 33,
    edge_limit.eventually (eventually_lt_nhds ha)] with k hk hv
  intro j hj p hp
  rcases le_or_gt p.1 (edge k) with hx|hx
  · have hi := left_join (later_smooth hs k) hh (near_part hm hk) hx j
    rw [hi]
    exact hu _ hj _ hp (hx.trans hv.le)
  rw [later,right_join (far_part hm hk) hx j,sub_self,norm_zero]
  exact he

theorem eventually_equal (hm : Monotone F) (hs : slowCount F) (x : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ y : ℝ, later F k (x,y) = Last.hill 0 (x,y) ∧
      ∀ j : ℕ, iteratedFDeriv ℝ j (later F k) (x,y) =
        iteratedFDeriv ℝ j (Last.hill 0) (x,y) := by
  rcases le_or_gt x 0 with hx|hx
  · apply Eventually.of_forall
    intro k y
    refine ⟨rests _ _ hx,?_⟩
    exact fun j => left_join (later_smooth hs k) (Last.outcome 0).1.smooth
      (fun q h => rests _ q h.le) hx j
  filter_upwards [eventually_ge_atTop 33,
    edge_limit.eventually (eventually_lt_nhds hx)] with k hk hv
  intro y
  exact ⟨far_part hm hk (x,y) hv,fun j => right_join (far_part hm hk) hv j⟩

theorem ultimately_local (hm : Monotone F) (he : 0 < ε) :
    ∀ᶠ k in atTop, Local ε (later F k) (Last.hill 0) := by
  obtain ⟨m,hm'⟩ := local_prefix he
  filter_upwards [eventually_ge_atTop m] with k hk
  rw [← zero_design]
  exact hm' ((silent hm k).mono hk)

theorem eventually_agrees (hm : Monotone F) (hs : slowCount F) (he : 0 < ε) :
    ∀ᶠ k in atTop, (∀ p, |later F k p-Last.hill 0 p| < ε) ∧
      (∀ a, ε ≤ |a-400| → Water.Detour.dry (later F k) a = Water.Detour.dry (Last.hill 0) a) ∧
      (∀ δ ≥ ε, L (later F k) δ = L (Last.hill 0) δ) := by
  filter_upwards [ultimately_local hm he] with k hk
  have hp := summit_pass (built (absorb (late_slow hs k)))
  exact ⟨hk.close he,fun _ => hk.water he,
    fun _ => hk.length hp (Last.outcome 0).2.2.1 he⟩

end Collection
end Detours
