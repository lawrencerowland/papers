import Climb.Recover
import Mathlib.Analysis.Convex.Slope
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

variable {l w ε : ℝ} {φ : ℝ → ℝ}

open Climb.Ring

/-- Either the two shortcut bills are too close in price to offset the trip to the
patch, or the common low-ascent walk already beats all such trips. -/
def blind (η : ℝ) (k : ℕ) (φ : ℝ → ℝ) :=
  φ (412+50*η) - φ (412-106*η) < 0.055 ∨
  4+3*(k:ℝ) ≤ φ (412-106*η) - φ 400

theorem no_patch (N : Ruler) (he : Ring.Small η) (hb : blind η k φ)
    (hm : Monotone φ) (i j) : same_on N (land k η i) (land k η j) φ := by
  intro d T c hw s hs
  by_contra h
  obtain ⟨hd,hc⟩ := both_bounds he hw.1 hs h
  have h₀ := hm hc
  rcases hb with h₁|h₂
  · linarith [hw.2.2 _ _ (quick_walk N he k i)]
  linarith [hw.2.2 _ _ (from_coord N (common_walk k he i)),length_bound k,
    (minimum N hw.2.1).1]

theorem blind_agree (N : Ruler) (he : Ring.Small η) (hb : blind η k φ)
    (hc : Continuous φ) (hm : Monotone φ) (i j) :
    matching N (land k η i) (land k η j) φ :=
  transfer_offers (Ring.admissible he k i) (Ring.admissible he k j) hc hm
    (no_patch N he hb hm i j) (no_patch N he hb hm j i)

theorem diminishing (he : Ring.Small η) (hk : scaled η k)
    (hφ : ConcaveOn ℝ (Ici 0) φ) : blind η k φ := by
  have h₁ : (400:ℝ) < 412-106*η := by linarith [he.2]
  have h₂ : 412-106*η < 412+50*η := by linarith [he.1]
  have hs := hφ.slope_anti_adjacent (show (400:ℝ) ∈ Ici 0 by norm_num)
    (show 412+50*η ∈ Ici 0 by rw [mem_Ici];linarith) h₁ h₂
  rw [div_le_div_iff₀ (sub_pos.mpr h₂) (sub_pos.mpr h₁)] at hs
  unfold blind
  by_contra! h
  have hl := mul_le_mul_of_nonneg_right h.1 (sub_pos.mpr h₁).le
  have hu := mul_le_mul_of_nonneg_right h.2.le (sub_pos.mpr h₂).le
  unfold scaled at hk
  linarith [he.2]

def controlled (ε : ℝ) (φ : ℝ → ℝ) :=
  (∀ a b : ℝ, a ≤ b → φ b - φ a ≤ (0.01/ε)*(b-a)) ∨ ConcaveOn ℝ (Ici 0) φ

theorem limited (hε : 0 < ε) (he : Ring.Small (ε/40)) (hk : scaled (ε/40) k)
    (hφ : controlled ε φ) : blind (ε/40) k φ := by
  rcases hφ with h|h
  · left
    exact (h (412-106*(ε/40)) (412+50*(ε/40)) (by linarith)).trans_lt (by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hε]
      linarith)
  exact diminishing he hk h

theorem waiver (w : ℝ) (hl : l ∈ Icc (0:ℝ) (0.01/ε)) :
    controlled ε (excess w l) := by
  left
  intro a b hab
  exact (fee_step w hl.1 hab).trans (mul_le_mul_of_nonneg_right hl.2 (sub_nonneg.mpr hab))

end Climb.Map
