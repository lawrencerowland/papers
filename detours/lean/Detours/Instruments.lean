import Detours.SlowWalks

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Ridge
variable {B : ℝ → ℝ} {ε : ℝ} {f : Plane → ℝ}

theorem gradual (hB : Tendsto B (𝓝[>] 0) atTop) (hf : Admissible f)
    (h : ∀ᶠ n : ℕ in atTop, L f (slack n) ≤ 265+6*steps B n) :
    Tendsto (fun δ => L f δ / B δ) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hB.eventually (eventually_gt_atTop 0),
      (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)] with d hd hd'
    exact ha.trans (div_pos (by linarith [basic hf hd']) hd)
  intro c hc
  apply windows
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ((many_steps hB).comp (tendsto_add_atTop_nat 1))
  filter_upwards [reads hB,(tendsto_add_atTop_nat 1).eventually h,
    ht.eventually (eventually_gt_atTop (265/c))] with n hn he ha
  intro δ hd
  let k := (steps B (n+1) : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hp := slack_pos (Nat.succ_pos n)
  have hu : (k+1)^2 ≤ B δ := hn δ ⟨hp.trans_le hd.1,hd.2⟩
  have hl : L f δ ≤ 265 + 6*k := (monotone_length hf hp hd.1).trans he
  apply (div_lt_iff₀ (lt_of_lt_of_le (by positivity : 0 < (k+1)^2) hu)).2
  have hb : 265 < c*k := by rw [mul_comm];exact (div_lt_iff₀ hc).mp ha
  calc
    _ ≤ 265*(k+1) := by linarith
    _ < c*(k+1)*(k+1) := mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ = c*(k+1)^2 := by ring
    _ ≤ c*B δ := mul_le_mul_of_nonneg_left hu hc.le

theorem easy_regular : ContinuousOn (L (Last.hill 0)) (Ioi 0) := by
  have hh := land_rises (Ridge.constant 0)
  rw [show land (fun _ => 0) = Last.hill 0 from rfl] at hh
  exact continuous_length (Last.outcome 0).1 (Last.outcome 0).2.2.1 hh

end Collection
end Detours
