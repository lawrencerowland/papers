import Detours.Tables

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {x y : ℕ → ℝ}

/-- The cutoff above 400 makes each summand compactly supported. -/
def part (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ramp (x n) (x (n+1)) t * (1-smoothTransition (t-400))

theorem part_smooth (x : ℕ → ℝ) (n : ℕ) : ContDiff ℝ ∞ (part x n) := by
  unfold part ramp
  fun_prop

theorem Levels.next (h : Levels x) (n : ℕ) : x n < x (n+1) := h.rise (Nat.lt_succ_self n)

theorem Levels.compact (h : Levels x) (n : ℕ) : HasCompactSupport (part x n) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=x n) (b:=401))
  intro t ht
  rcases not_and_or.mp (show ¬(x n ≤ t ∧ t ≤ 401) from ht) with a|a
  · rw [part,before (h.next _) (le_of_not_ge a),zero_mul]
  rw [part,smoothTransition.one_of_one_le (by linarith : 1 ≤ t-400),sub_self,mul_zero]

def series (x y : ℕ → ℝ) (t : ℝ) := ∑' n, ((y (n+1)-y n) • part x n) t

/-- Choose the permitted vertical increments *after* the old contours are fixed. -/
theorem allowance (hx : Levels x) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ ∀ y, Levels y →
      (∀ n ≥ 1, y (n+1) - y n ≤ r n) → ContDiff ℝ ∞ (series x y) := by
  obtain ⟨δ,hδ,c,hc,_⟩ :
      ∃ δ : ℕ → ℝ≥0, (∀ i : ℕ, 0 < δ i) ∧ ∃ c : ℝ≥0, HasSum δ c ∧ c < 1 :=
    NNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  have guard (n : ℕ) : ∃ r : ℝ, 0 < r ∧
      ∀ b ∈ Icc (0:ℝ) r, ∀ i ≤ n, ∀ t,
        ‖iteratedFDeriv ℝ i (b • part x n) t‖ ≤ (δ n : ℝ) := by
    have bounds (i : ℕ) : ∃ R, ∀ t, ‖iteratedFDeriv ℝ i (part x n) t‖ ≤ R := by
      have H : BddAbove (range fun t => ‖iteratedFDeriv ℝ i (part x n) t‖) := by
        apply ((part_smooth x n).continuous_iteratedFDeriv
          (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
        apply HasCompactSupport.comp_left _ norm_zero
        apply (hx.compact n).iteratedFDeriv
      obtain ⟨R,hR⟩ := H
      exact ⟨R,fun t => hR (mem_range_self t)⟩
    choose R hR using bounds
    let M := max (((Finset.range (n+1)).image R).max' (by simp)) 1
    have hm : 0 < M := zero_lt_one.trans_le (le_max_right ..)
    have hd : 0 < δ n := hδ n
    refine ⟨(δ n:ℝ)/M,by positivity,?_⟩
    intro b hb i hi t
    have ht : ‖iteratedFDeriv ℝ i (part x n) t‖ ≤ M := by
      apply le_trans (hR i t)
      apply le_trans _ (le_max_left _ _)
      apply Finset.le_max'
      apply Finset.mem_image_of_mem
      exact Finset.mem_range.mpr (by omega)
    rw [iteratedFDeriv_const_smul_apply (a:=b) (i:=i) (x:=t) ((part_smooth x n).contDiffAt.of_le (mod_cast le_top)),
      norm_smul,Real.norm_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_left ht hb.1).trans ((le_div_iff₀ hm).mp hb.2)
  choose r hr hh using guard
  refine ⟨r,hr,?_⟩
  intro y hy h
  apply contDiff_tsum_of_eventually
    (f:=fun n => (y (n+1)-y n) • part x n)
    (fun n => (part_smooth x n).const_smul (y (n+1)-y n)) (fun k _ => (NNReal.hasSum_coe.2 hc).summable)
  intro i _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop 1] with n hi hn
  exact hh n _ ⟨(sub_pos.mpr (hy.next n)).le,h n hn⟩ i hi

end Jump
end Detours
