import Grooves.Bump
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- Unit tents on the first n cells of the positive half-line. -/
def series (n : ℕ) (e x : ℝ) := ∑ j ∈ Finset.range n, bump e (x-j)

variable {n j i : ℕ} {e x y h : ℝ}

@[fun_prop] theorem series_smooth (n : ℕ) (e : ℝ) : ContDiff ℝ ∞ (series n e) := by
  unfold series
  fun_prop

theorem series_nn (he : 0 < e) (n : ℕ) (x : ℝ) : 0 ≤ series n e x :=
  Finset.sum_nonneg (fun _ _ => (bump_bounds he _).1)

theorem series_out (he : 0 < e) (h : x ≤ 0 ∨ (n:ℝ) ≤ x) :
    series n e x = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply bump_zero he
  have h₁ : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
  rcases h with h|h
  · left;linarith [(Nat.cast_nonneg (α:=ℝ) j)]
  right;linarith

theorem series_eq (he : 0 < e) (hj : j < n) (h : x ∈ Icc (j:ℝ) (j+1)) :
    series n e x = bump e (x-j) := by
  apply Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)
  intro i _ hi
  apply bump_zero he
  rcases lt_or_gt_of_ne hi with ha|ha
  · have h1 : (i:ℝ)+1 ≤ j := by exact_mod_cast ha
    right;linarith [h.1]
  have h1 : (j:ℝ)+1 ≤ i := by exact_mod_cast ha
  left;linarith [h.2]

theorem series_zero (he : 0 < e) (n j : ℕ) : series n e j = 0 := by
  rcases lt_or_ge j n with h|h
  · rw [series_eq he h (by simp : (j:ℝ) ∈ Icc (j:ℝ) (j+1)),sub_self,
      bump_zero he (Or.inl le_rfl)]
  exact series_out he (Or.inr (by exact_mod_cast h))

theorem series_mid (he : 0 < e) (hj : j < n) : series n e (j+1/2) = 1 := by
  rw [series_eq he hj (by constructor <;> linarith :
    (j:ℝ)+1/2 ∈ Icc (j:ℝ) (j+1)),add_sub_cancel_left,bump_mid he]

theorem series_cell (he : 0 < e) (h : series n e x ≠ 0) :
    ∃ j < n, x ∈ Icc (j:ℝ) (j+1) := by
  by_contra! ha
  apply h
  apply Finset.sum_eq_zero
  intro j hj
  apply bump_zero he
  by_contra! hc
  exact ha j (Finset.mem_range.mp hj) ⟨by linarith [hc.1],by linarith [hc.2]⟩

theorem series_bounds (he : 0 < e) (n : ℕ) (x : ℝ) :
    series n e x ∈ Icc (0:ℝ) 1 := by
  by_cases h : series n e x = 0
  · simp [h]
  obtain ⟨i,hi,hh⟩ := series_cell he h
  rw [series_eq he hi hh]
  exact bump_bounds he _

theorem series_diff (he : 0 < e) (n : ℕ) (x y : ℝ) :
    series n e x-series n e y ≤ 2*(1+e)^2*|x-y| := by
  by_cases h : series n e x = 0
  · rw [h]
    exact (sub_nonpos.mpr (series_nn he _ _)).trans (by positivity)
  obtain ⟨i,hi,hh⟩ := series_cell he h
  have hl : bump e (y-i) ≤ series n e y :=
    Finset.single_le_sum (f:=fun j : ℕ => bump e (y-j))
      (fun _ _ => (bump_bounds he _).1) (Finset.mem_range.mpr hi)
  rw [series_eq he hi hh]
  apply (sub_le_sub_left hl _).trans
  apply (le_abs_self _).trans
  have ha := bump_lip he (x-i) (y-i)
  rwa [sub_sub_sub_cancel_right] at ha

theorem series_lip (he : 0 < e) (n : ℕ) (x y : ℝ) :
    |series n e x-series n e y| ≤ 2*(1+e)^2*|x-y| := by
  have h := series_diff he n y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith,series_diff he n x y⟩

end Sharp
end Grooves
