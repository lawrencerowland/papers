import Detours.DipDecision

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

namespace Check

def gate (t : ℝ) := min 1 (max 0 (2*t))
def loss (a c t : ℝ) := a * gate (t+1) + c * gate t
def gain (b d t : ℝ) := b * gate (t+1/2) + d * gate (t-1/2)
def track (a b c d t : ℝ) := 800 - loss a c t + gain b d t
def stops (i : ℕ) : ℝ := min 1 ((i:ℝ) / 2 - 1)

theorem moving : Monotone gate := by
  intro x y h
  exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

theorem at_stops (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (B : ℝ) : Within (track a b c d) B ↔ a + c ≤ B := by
  constructor
  · intro h
    have hm : Monotone stops := by
      intro i j hij
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      exact min_le_min le_rfl (by linarith)
    have h4 := h 4 stops hm (by norm_num [stops]) (by norm_num [stops])
    have h0 : track a b c d (stops 0) = 800 := by norm_num [stops,track,loss,gain,gate,min_def,max_def]
    have h1 : track a b c d (stops 1) = 800-a := by norm_num [stops,track,loss,gain,gate,min_def,max_def]
    have h2 : track a b c d (stops 2) = 800-a+b := by norm_num [stops,track,loss,gain,gate,min_def,max_def]
    have h3 : track a b c d (stops 3) = 800-(a+c)+b := by norm_num [stops,track,loss,gain,gate,min_def,max_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, h1, h2, h3, zero_add] at h4
    linarith [le_max_left ((800:ℝ)-(800-a)) 0,le_max_left (800-a+b-(800-(a+c)+b)) 0,
      le_max_right (800-a-(800-a+b)) (0:ℝ),
      le_max_right (800-(a+c)+b-track a b c d (stops 4)) (0:ℝ)]
  intro h
  apply account_iff.mp
  refine ⟨loss a c,?_,?_⟩
  · norm_num [loss,gate,min_def,max_def];exact h
  intro s t _ hst _
  have hl : loss a c s ≤ loss a c t := add_le_add
    (mul_le_mul_of_nonneg_left (moving (by linarith)) ha)
    (mul_le_mul_of_nonneg_left (moving hst) hc)
  have hg : gain b d s ≤ gain b d t := add_le_add
    (mul_le_mul_of_nonneg_left (moving (by linarith)) hb)
    (mul_le_mul_of_nonneg_left (moving (by linarith)) hd)
  exact ⟨hl,by unfold track;linarith⟩

theorem sample :
    (∀ B, Within (track 200 10 110 300) B ↔ 310 ≤ B) ∧
    (∀ B, Within (track 300.5 0 0 300.5) B ↔ 300.5 ≤ B) ∧
    (∀ B, Within (track 300 50 150 400) B ↔ 450 ≤ B) := by
  refine ⟨fun B => ?_,fun B => ?_,fun B => ?_⟩ <;>
    rw [at_stops _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

end Check

end Descent
end Detours
