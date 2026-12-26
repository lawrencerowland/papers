import Detours.Allowance

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {x y : ℕ → ℝ} {t r : ℝ}

def label (x y : ℕ → ℝ) (r t : ℝ) :=
  y 0 - (x 0-t)*smoothTransition ((x 0-t)/r) + series x y t +
    (400-y 0)*smoothTransition (t-400) + (t-400)*smoothTransition ((t-400)/r)

theorem label_smooth (x y : ℕ → ℝ) (r : ℝ) (h : ContDiff ℝ ∞ (series x y)) :
    ContDiff ℝ ∞ (label x y r) := by
  unfold label
  fun_prop

theorem label_left (hx : Levels x) (y : ℕ → ℝ) (hr : 0 < r) (ht : t ≤ x 0) :
    label x y r t = y 0 - (x 0-t)*smoothTransition ((x 0-t)/r) := by
  have hh : series x y t = 0 := by
    unfold series
    rw [tsum_eq_sum (s:= (∅ : Finset ℕ)), Finset.sum_empty]
    intro i _
    rw [Pi.smul_apply,part,before (hx.next i) (ht.trans (hx.rise.monotone (Nat.zero_le _))),
      zero_mul,smul_zero]
  have h := sub_nonpos.mpr (ht.trans (hx.low _).le)
  rw [label,hh,smoothTransition.zero_of_nonpos h,smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg h hr.le)]
  ring

theorem Levels.sum (hy : Levels y) :
    HasSum (fun i => y (i+1)-y i) (400-y 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (sub_pos.mpr (hy.next i)).le)]
  simpa only [Finset.sum_range_sub] using hy.top.sub_const (y 0)

theorem label_right (hx : Levels x) (hy : Levels y) (hr : 0 < r) (ht : 400 ≤ t) :
    label x y r t = 400 + (t-400)*smoothTransition ((t-400)/r) := by
  have hh : series x y t = (400-y 0)*(1-smoothTransition (t-400)) := by
    unfold series
    rw [← (hy.sum.mul_right (1-smoothTransition (t-400))).tsum_eq]
    apply tsum_congr
    intro i
    rw [Pi.smul_apply,part,after (hx.next i) ((hx.low _).le.trans ht),one_mul,smul_eq_mul]
  have h := sub_nonpos.mpr ((hx.low 0).le.trans ht)
  rw [label,hh,smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hr.le)]
  ring

theorem interval_value (hx : Levels x) (y : ℕ → ℝ) (hr : 0 < r) {n : ℕ}
    (ht : t ∈ Icc (x n) (x (n+1))) :
    label x y r t = Paired.segment (x n) (x (n+1)) (y n) (y (n+1)) t := by
  have h₁ := sub_nonpos.mpr ((hx.rise.monotone (Nat.zero_le _)).trans ht.1)
  have h₂ := sub_nonpos.mpr (ht.2.trans (hx.low _).le)
  have hs : series x y t = (y n-y 0) + (y (n+1)-y n)*ramp (x n) (x (n+1)) t := by
    unfold series
    rw [tsum_eq_sum (s:=Finset.range (n+1)),Finset.sum_range_succ]
    · congr 1
      · rw [← Finset.sum_range_sub y n]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i+1 ≤ n := Finset.mem_range.mp hi
        rw [Pi.smul_apply,part,after (hx.next _) ((hx.rise.monotone hi').trans ht.1),
            smoothTransition.zero_of_nonpos h₂,sub_zero,one_mul,smul_eq_mul,mul_one]
      rw [Pi.smul_apply,part,smoothTransition.zero_of_nonpos h₂,sub_zero,mul_one,smul_eq_mul]
    intro i hi
    have hi' : n+1 ≤ i := le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    rw [Pi.smul_apply,part,before (hx.next _) (ht.2.trans (hx.rise.monotone hi')),
      zero_mul,smul_zero]
  rw [label,hs,smoothTransition.zero_of_nonpos h₂,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h₁ hr.le),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h₂ hr.le),Paired.segment]
  ring

theorem knot (hx : Levels x) (y : ℕ → ℝ) (hr : 0 < r) (n : ℕ) :
    label x y r (x n) = y n := by
  rw [interval_value hx y hr (left_mem_Icc.mpr (hx.next n).le),
    Paired.segment,before (hx.next _) le_rfl,mul_zero,add_zero]

theorem label_top (hx : Levels x) (hy : Levels y) (hr : 0 < r) :
    label x y r 400 = 400 := by
  rw [label_right hx hy hr le_rfl,sub_self,zero_mul,add_zero]

end Jump
end Detours
