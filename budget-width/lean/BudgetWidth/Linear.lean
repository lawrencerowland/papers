import BudgetWidth.Sweep

noncomputable section
open Set MeasureTheory
namespace BudgetWidth
variable {m M R α : ℝ} {k : ℕ}

def series (M R : ℝ) (k : ℕ) := (M - M / R^k)/(R-1)

theorem series_eq (M : ℝ) (hr : 1 < R) (k : ℕ) :
    series M R k = ∑ j ∈ Finset.range k, scale M R (j+1) := by
  have tel (n : ℕ) : (R-1) * (∑ j ∈ Finset.range n, scale M R (j+1)) =
      M - scale M R n := by
    induction n with
    | zero => simp [scale_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih]
      linarith [scale_step M (by linarith : 0 < R) n]
  exact (div_eq_iff (by linarith : R-1 ≠ 0)).mpr (by rw [mul_comm]; exact (tel k).symm)

theorem linear_limit (a t M : ℝ) (hr : 1 < R) (k : ℕ) :
    limit (fun d => a*d) t M R k = t + a * series M R k := by
  rw [series_eq M hr,limit,Finset.mul_sum]
  apply congrArg (t + ·)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : ContinuousAt (fun d : ℝ => a*d) (scale M R (i+1)) := by fun_prop
  exact leftLim_eq_of_tendsto Filter.NeBot.ne' hc.continuousWithinAt

theorem linear_fixed (hm : 0 < m) (hr : 1 < R) (ha : 0 ≤ α)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) fixed (fun d => α*d) m M R) (2*α * series M R k) := by
  have h := fixed_sharp (η:=fun d => α*d) hm hr
    (fun _ _ h => mul_le_mul_of_nonneg_left h ha) (mul_nonneg ha hm.le) lo hi
  rw [show twice (fun d => α*d) = (fun d => 2*α*d) by funext; unfold twice; ring,
      linear_limit _ _ _ hr,zero_add] at h
  exact h

theorem linear_varying (hm : 0 < m) (hr : 1 < R) (ha : 0 ≤ α)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) varying (fun d => α*d) m M R)
      (2*α*M + 4*α * series M R k) := by
  have h := varying_sharp (η:=fun d => α*d) hm hr
    (fun _ _ h => mul_le_mul_of_nonneg_left h ha) (mul_nonneg ha hm.le) lo hi
  rw [show twice (twice (fun d => α*d)) = (fun d => 4*α*d) by funext; unfold twice; ring,
      linear_limit _ _ _ hr,show twice (fun d => α*d) M = 2*α*M by unfold twice; ring] at h
  exact h

end BudgetWidth
