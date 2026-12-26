import Detours.Universal

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

/-- On the k-th marked level n = 32+k⁴, the two targets are
a million to the powers k² and (k-1)². Odd k favours the first. -/
def rung (k : ℕ) := 32 + k^4
def stepNo (n : ℕ) := Nat.sqrt (Nat.sqrt (n-32))
def latest (i k : ℕ) := if k%2 = i%2 then k else k-1
def target (i n : ℕ) := (1000000:ℕ)^((latest i (stepNo n))^2)
def exhibit (i : ℕ) := mountain (increments (target i))

theorem where_step (k : ℕ) : stepNo (rung k) = k := by
  rw [stepNo,rung,Nat.add_sub_cancel_left,show k^4 = (k*k)*(k*k) by ring,
    Nat.sqrt_eq,Nat.sqrt_eq]

theorem last_index (i k : ℕ) : latest i k ≤ k := by unfold latest;split <;> omega

theorem target_up (i : ℕ) : Monotone (target i) := by
  intro m n h
  have hs : stepNo m ≤ stepNo n := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.sub_le_sub_right h _))
  have ht : latest i (stepNo m) ≤ latest i (stepNo n) := by
    unfold latest
    split <;> split <;> omega
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left ht 2)

theorem shrunk (i n : ℕ) :
    (latest i (stepNo n))^2 * (latest i (stepNo n))^2 ≤ n := by
  have he := Nat.pow_le_pow_left (last_index i (stepNo n)) 2
  have ht : (latest i (stepNo n))^2 ≤ Nat.sqrt (n-32) :=
    he.trans (by rw [sq];exact Nat.sqrt_le _)
  exact (Nat.mul_le_mul ht ht).trans ((Nat.sqrt_le _).trans (Nat.sub_le _ _))

theorem target_slow (i : ℕ) : slowCount (target i) := by
  intro c hc
  let A := log 1000000
  have ha : 0 ≤ A := Real.log_nonneg (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((A/c)^2)),eventually_gt_atTop 0] with n hn hn'
  let t := (latest i (stepNo n))^2
  have hs : (t:ℝ)*t ≤ n := by exact_mod_cast shrunk i n
  have ht : (t:ℝ)*A ≤ c*n := by
    have hr : (t:ℝ) ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hl : A/c ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le hn
    have hu := mul_le_mul hr hl (by positivity : 0 ≤ A/c) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _),← mul_div_assoc,div_le_iff₀ hc] at hu
    linarith
  change (((1000000:ℕ)^t:ℕ):ℝ) ≤ _
  rw [Nat.cast_pow]
  norm_num
  apply le_trans _ (Real.exp_le_exp.mpr ht)
  rw [Real.exp_nat_mul,show exp A = 1000000 from Real.exp_log (by norm_num)]

theorem target_grows (i : ℕ) : Tendsto (target i) atTop atTop := by
  apply (target_up i).tendsto_atTop_atTop
  intro b
  refine ⟨rung (b+1),?_⟩
  rw [target,where_step]
  have h : b ≤ latest i (b+1) := by unfold latest;split <;> omega
  have ht : b ≤ (latest i (b+1))^2 := by nlinarith
  apply ht.trans
  generalize latest i (b+1)^2 = t
  induction t with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < (1000000:ℕ)^n := by positivity
    omega

theorem example_checked (i : ℕ) :
    Last.same (exhibit i) (Last.hill 0) ∧ alternatives (exhibit i) 1 ∧
    ∀ n ≥ 33, L (exhibit i) (slack n) ∈
      Icc ((target i n:ℝ)/8) (265+6*(target i n:ℝ)) := by
  have hs := absorb (target_slow i)
  have hw := built hs
  refine ⟨reference hw,fixed_outcome hw (oscillating (target_grows i)),?_⟩
  intro n hn
  have h := sandwich hs (by omega : 32 ≤ n)
  rw [budget (target_up i) le_rfl hn,budget (target_up i) (by norm_num) hn] at h
  exact h


/-- The guaranteed factor already exceeds 461 at the first marked level. -/
theorem reversal {k i j : ℕ} (hk : 1 ≤ k) (hi : k%2 = i%2) (hj : k%2 ≠ j%2) :
    (1000000:ℝ)^(2*k-1) * L (exhibit j) (slack (rung k)) ≤
      2168 * L (exhibit i) (slack (rung k)) := by
  have hn : 33 ≤ rung k := by
    have hu : 0 < k^4 := pow_pos hk _
    unfold rung
    omega
  have h₁ := ((example_checked i).2.2 (rung k) hn).1
  have h₂ := ((example_checked j).2.2 (rung k) hn).2
  rw [target,where_step,latest,if_pos hi,Nat.cast_pow] at h₁
  rw [target,where_step,latest,if_neg hj,Nat.cast_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have ht : 1 ≤ (1000000:ℝ)^((k-1)^2) := one_le_pow₀ (by norm_num)
  have he : 2*k-1 + (k-1)^2 = k^2 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hm,Nat.succ_sub_one,Nat.succ_eq_add_one,
      show 2*(m+1)-1 = 2*m+1 by omega]
    ring
  refine le_trans (mul_le_mul_of_nonneg_left (show L (exhibit j) (slack (rung k)) ≤
    271 * (1000000:ℝ)^((k-1)^2) by linarith) (by positivity)) ?_
  rw [mul_left_comm,← pow_add,he]
  linarith

end Route
end Waves
end Detours
