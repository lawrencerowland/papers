import Detours.Classify

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

/-- At index i the radius used for a square is u/(8*sqrt(i+1)). -/
def a (i : ℕ) : ℝ := √((i:ℝ)+1)
def rad (u : ℝ) (i : ℕ) := u / (8 * a i)

theorem a_sq (i : ℕ) : a i ^ 2 = (i:ℝ)+1 := Real.sq_sqrt (by positivity)

theorem one_a (i : ℕ) : 1 ≤ a i := by
  exact (Real.one_le_sqrt).mpr (by simp)

theorem pos_a (i : ℕ) : 0 < a i := zero_lt_one.trans_le (one_a i)

variable {u : ℝ} {i j : ℕ}

theorem radius (hu : 0 < u) (i : ℕ) : 0 < rad u i ∧ rad u i ≤ u := by
  unfold rad
  have hp := pos_a i
  exact ⟨by positivity,div_le_self hu.le (by linarith [one_a i])⟩

theorem gap (h : i < j) : 1 ≤ (a j - a i)*(4*a i) := by
  have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
  have hw : 1 ≤ a j ^ 2 - a i ^ 2 := by rw [a_sq,a_sq];linarith
  have hs : a i ≤ a j := by nlinarith [pos_a j,pos_a i]
  rcases le_total (a i+1) (a j) with hb|hb
  · nlinarith [one_a i]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 4*a i-(a j+a i) by linarith [one_a i])]

theorem separate (hu : 0 < u) (h : i < j) :
    rad u i + rad u j ≤ a j*u - a i*u := by
  have hi := pos_a i
  have hj := pos_a j
  have ha : a i ≤ a j := Real.sqrt_le_sqrt
    (add_le_add_right (Nat.cast_le.mpr h.le) 1)
  have hr : rad u j ≤ rad u i :=
    div_le_div_of_nonneg_left hu.le (by positivity) (by linarith)
  apply le_trans (add_le_add le_rfl hr)
  unfold rad
  rw [← add_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (gap h) hu.le]

theorem price (i : ℕ) (u : ℝ) :
    4*(rad u i)^2 = (u^2/16) * (1/((i:ℝ)+1)) := by
  unfold rad
  rw [div_pow,mul_pow,a_sq]
  field_simp
  ring

end Jump
end Detours
