import Climb.Short
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

theorem length_bound (k : ℕ) : 4 + 0.8*π*(k:ℝ) ≤ 4 + 3*(k:ℝ) := by
  have hh := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (Nat.cast_nonneg (α := ℝ) k)
  linarith [Nat.cast_nonneg (α := ℝ) k]

def Narrow (η : ℝ) (k : ℕ) := η*(4+3*(k:ℝ)) ≤ 0.006

theorem agrees (he : Small η) (hk : Narrow η k) (i j) :
    agreement (land k η i) (land k η j) := by
  intro l hl d T c hw s hs
  by_contra h
  obtain ⟨hd,hb⟩ := price_floor he hw.1 hs h
  rcases le_total l ((4+3*(k:ℝ))/10) with hlow|hlow
  · have hf := hw.2.2 _ _ (direct he k i)
    have h₀ := mul_le_mul_of_nonneg_left hlow he.1.le
    have h₁ := mul_le_mul_of_nonneg_left hb hl.le
    unfold Narrow at hk
    linarith
  have hf := hw.2.2 _ _ (common_walk k he i)
  have h₀ : 410 ≤ c := by linarith [he.2]
  linarith [mul_le_mul_of_nonneg_left h₀ hl.le,length_bound k]

theorem choices (he : Small η) (hk : Narrow η k) (i j) :
    shares (land k η i) (land k η j) :=
  all_prices (admissible he k i) (admissible he k j) (agrees he hk i j) (agrees he hk j i)

theorem hard_caps (he : Small η) (k i) (ha : 400 ≤ a) :
    ∃ d, shortest (land k η i) a d := by
  have hc := (fits_iff.mp (common_walk k he i)).bigger ha
  exact min_exists (smooth k η i).continuous (fits_iff.mpr hc)

theorem gap_at (he : Small η) (n : ℕ) (ha : 412 ≤ a) (hu : a < 412+44*η) :
    ∃ d e, shortest (land (n+1) η false) a d ∧ shortest (land (n+1) η true) a e ∧
      d ≤ 8.2 ∧ 0.7*(n:ℝ) ≤ e := by
  obtain ⟨d,hd⟩ := hard_caps he (n+1) false (show 400 ≤ a by linarith)
  obtain ⟨e,he'⟩ := hard_caps he (n+1) true (show 400 ≤ a by linarith)
  exact ⟨d,e,hd,he',hd.2 _ (fits_iff.mpr ((fits_iff.mp (short_walk he (n+1))).bigger ha)),
    winding he n he'.1 hu⟩

end Climb.Ring
