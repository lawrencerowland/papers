import Detours.DipReroute

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

/-- Only strip 32 is active on the reference. A new hill agrees
    with it on strips 0 through 2048 before taking up its own plan. -/
def one : Plan := fun n => if n = 32 then 1 else 0
def altered (R : ℝ → ℝ) (k : ℕ) : Plan := fun n =>
  if n < max 2049 k then one n else schedule R n

theorem one_turn : one 32 = 1 := by norm_num [one]

theorem one_slow : Slow (frequency one) := by
  intro j
  filter_upwards [eventually_gt_atTop 32] with n hn
  cases j with
  | zero => rw [pow_zero,Real.one_le_exp_iff];positivity
  | succ j => simp [frequency,one,hn.ne'];positivity

theorem altered_tail (R : ℝ → ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, altered R k n = schedule R n := by
  filter_upwards [eventually_ge_atTop (max 2049 k)] with n hn
  exact if_neg hn.not_gt

theorem shared_part (R : ℝ → ℝ) (k : ℕ) : Agree 2049 one (altered R k) :=
  fun _ hn => (if_pos (hn.trans_le (le_max_left _ k))).symm

theorem altered_slow {R : ℝ → ℝ} (hR : Subpower R) (k : ℕ) :
    Slow (frequency (altered R k)) := by
  intro j
  filter_upwards [altered_tail R k,slow_schedule hR j] with n he hn
  simpa only [frequency,he] using hn

theorem two_readings {R : ℝ → ℝ} (hR : Subpower R) (k : ℕ) :
    Admissible (hills (altered R k)) ∧ bestPass (hills (altered R k)) = 400 ∧
    Last.same (hills one) (hills (altered R k)) ∧
    (∀ a d, crosses (hills one) a d ↔ crosses (hills (altered R k)) a d) ∧
    (∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C*(1+|R δ|) < D (hills (altered R k)) δ) := by
  have ha := altered_slow hR k
  have hw := works_sway ha
  exact ⟨valid_land hw,summit_pass hw,Ridge.records (works_sway one_slow) hw,
    same_lengths one_slow ha one_turn (shared_part R k),steep hR ha (altered_tail R k)⟩

end Descent
end Detours
