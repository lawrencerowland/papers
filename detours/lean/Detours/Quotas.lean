import Detours.Bands

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff Classical
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Pattern
open Waves Waves.Route

/-- The end and interior marks of a two-step band. -/
def anchor (i : ℕ) := 33+2*i
def innerMark (i : ℕ) := anchor i + 1

def sparse (e : ℕ → ℕ) :=
  Tendsto (fun N : ℕ => ((∑ i ∈ Finset.range N, e i : ℕ) : ℝ)/N) atTop (𝓝 0)

/-- The twelve extra doublings absorb the comparison constants. -/
def charge (x : ℕ) := if x = 0 then 0 else x+12
def expense (e : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, charge (e i)
def quota (e : ℕ → ℕ) (n : ℕ) : ℕ := (512+n)*2^(expense e n)

variable {e : ℕ → ℕ} {i n : ℕ}

theorem step (e : ℕ → ℕ) (i : ℕ) :
    expense e (i+1) = expense e i + charge (e i) :=
  Finset.sum_range_succ _ _

theorem limit_cost (e : ℕ → ℕ) (n : ℕ) :
    expense e n ≤ 13 * ∑ j ∈ Finset.range n, e j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold charge
  split <;> omega

theorem least (e : ℕ → ℕ) (i : ℕ) : 512+i ≤ quota e i := by
  unfold quota
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem rising_quota (e : ℕ → ℕ) : Monotone (quota e) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold quota
  rw [step]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem allowed (h : sparse e) : slowCount (quota e) := by
  intro c hc
  have hp : 0 < c/26 := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hp),linear_price 513 (half_pos hc),
    eventually_ge_atTop 1] with n hn hl hn'
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hp' : 0 < (n:ℝ) := by linarith
  have ht : ((∑ i ∈ Finset.range n, e i : ℕ):ℝ) / n < c/26 := hn
  have hu := (div_lt_iff₀ hp').mp ht
  have hk : (expense e n:ℝ) ≤ 13*((∑ i ∈ Finset.range n, e i : ℕ):ℝ) := by
    exact_mod_cast limit_cost e n
  have hb : (2:ℝ) ^ (expense e n) ≤ exp (c/2*n) := by
    have hy := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (expense e n)
    rw [← Real.exp_nat_mul] at hy
    exact hy.trans (Real.exp_le_exp.mpr (by linarith))
  rw [quota,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show c*n = c/2*n + c/2*n by ring,Real.exp_add]
  exact mul_le_mul (by linarith : (512:ℝ)+n ≤ exp (c/2*n)) hb (by positivity) (Real.exp_pos _).le

/-- The designated hill takes the increase one mark earlier. -/
def position (lead : ℕ → Bool) (n : ℕ) :=
  (n-33)/2 + if (n-33)%2 = 1 ∧ lead ((n-33)/2) then 1 else 0

theorem at_anchor (lead : ℕ → Bool) (i : ℕ) : position lead (anchor i) = i := by
  unfold position anchor
  rw [if_neg (by omega)];omega

theorem at_middle (lead : ℕ → Bool) (i : ℕ) :
    position lead (innerMark i) = if lead i then i+1 else i := by
  unfold position innerMark anchor
  rw [show (33+2*i+1-33)/2 = i by omega,show (33+2*i+1-33)%2 = 1 by omega]
  simp only [true_and]
  split <;> omega

theorem moving (lead : ℕ → Bool) : Monotone (position lead) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold position
  split <;> split <;> omega

theorem ready (h : sparse e) (lead : ℕ → Bool) :
    slowCount (quota e ∘ position lead) := by
  intro c hc
  filter_upwards [allowed h c hc] with n hn
  have hp : position lead n ≤ n := by
    unfold position;split <;> omega
  exact (Nat.cast_le.mpr (rising_quota e hp)).trans hn

theorem unbounded (e : ℕ → ℕ) (lead : ℕ → Bool) :
    Tendsto (quota e ∘ position lead) atTop atTop := by
  apply ((rising_quota e).comp (moving lead)).tendsto_atTop_atTop
  intro n
  refine ⟨anchor n,?_⟩
  rw [Function.comp_apply,at_anchor]
  exact (Nat.le_add_left _ _).trans (least e n)

end Pattern
end Detours
