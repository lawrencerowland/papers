import Detours.Range

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

/-- The target sequence may have plateaux and arbitrarily large jumps. -/
def slowCount (F : Plan) := ∀ c : ℝ, 0 < c →
  ∀ᶠ n : ℕ in atTop, (F n:ℝ) ≤ exp (c*n)

def count (F : Plan) (n : ℕ) := if n ≤ 32 then 0 else F n
def increments (F : Plan) (n : ℕ) := count F (n+1)-count F n

variable {F : Plan} {n k : ℕ} {f : Plane → ℝ}

theorem increasing (h : Monotone F) : Monotone (count F) := by
  intro i j he
  unfold count
  split
  · exact Nat.zero_le _
  rw [if_neg (by omega)]
  exact h he

theorem budget (h : Monotone F) (hk : k ≤ 32) (hn : 33 ≤ n) :
    total (increments F) k n = F n := by
  unfold total increments
  simp_rw [Nat.cast_sub (increasing h (Nat.le_succ _))]
  rw [Finset.sum_Ico_sub (fun t => (count F t:ℝ)) (by omega : k ≤ n)]
  simp only [count,if_pos hk,if_neg (by omega : ¬n ≤ 32),Nat.cast_zero,sub_zero]

theorem absorb (h : slowCount F) : Slow (frequency (increments F)) := by
  intro j
  by_cases hj : j = 0
  · subst j
    exact Eventually.of_forall (fun n => by rw [pow_zero,Real.one_le_exp_iff];positivity)
  let q : ℝ := 1/(6*j)
  have hq : 0 < q := by unfold q;positivity
  have ht : Tendsto (fun n : ℕ => exp (q*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h q hq),
      ht.eventually (eventually_ge_atTop (4*π)),eventually_ge_atTop 33] with n hn hp hn'
  have hi : increments F n ≤ F (n+1) := by
    unfold increments
    apply (Nat.sub_le _ _).trans
    rw [count,if_neg (by omega : ¬ n+1 ≤ 32)]
  have hg : |frequency (increments F) n| ≤ exp (q*n+q*((n:ℝ)+1)) := by
    rw [frequency,abs_of_nonneg (by positivity),Real.exp_add]
    exact mul_le_mul hp ((Nat.cast_le.mpr hi).trans (by simpa using hn))
      (Nat.cast_nonneg _) (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (abs_nonneg _) hg j).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  unfold q
  field_simp
  linarith [show 33 ≤ (n:ℝ) by exact_mod_cast hn']

theorem unending (h : Tendsto F atTop atTop) :
    ∀ k : ℕ, ∃ n ≥ k, 1 ≤ increments F n := by
  intro k
  by_contra! h'
  let m := max 33 k
  have hb (n : ℕ) (hn : m ≤ n) : count F n ≤ count F m := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hh := h' n ((le_max_right _ _).trans hn)
      unfold increments at hh
      omega
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop m).and
    (h.eventually (eventually_gt_atTop (count F m)))).exists
  have hh := hb n hn
  rw [count,if_neg (show ¬ n ≤ 32 by unfold m at hn;omega)] at hh
  exact he.not_ge hh

theorem oscillating (h : Tendsto F atTop atTop) : Oscillates (line (increments F)) := by
  intro b hb
  obtain ⟨k,hk⟩ := exists_nat_gt (1/b)
  obtain ⟨n,hh,hm⟩ := unending h (max 32 k)
  have hn : 32 ≤ n := (le_max_left _ _).trans hh
  have hu : 1/b < (n:ℝ) := hk.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hh))
  have hl : 1/(n:ℝ) ≤ b := by
    rw [div_le_iff₀ (by linarith [(show 0 < 1/b by positivity)] : 0 < (n:ℝ)),mul_comm]
    exact ((div_lt_iff₀ hb).mp hu).le
  have hi (i : ℕ) (hi : i ≤ increments F n) : row n (increments F n) i ∈ Ioc 0 b :=
    ⟨(row_bounds hn hm hi).1.1,(row_bounds hn hm hi).2.trans hl⟩
  refine ⟨⟨_,hi 0 (by omega),?_⟩,⟨_,hi 1 hm,?_⟩⟩
  · rw [line,peg hn hm (Nat.zero_le _),pow_zero]
  rw [line,peg hn hm hm,pow_one,neg_div]

theorem design (F : Plan) (hm : Monotone F) (hs : slowCount F) :
    ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧ Last.same g (Last.hill 0) ∧
      (Tendsto F atTop atTop → alternatives g 1) ∧
      ∀ n ≥ 33, L g (slack n) ∈ Icc ((F n:ℝ)/8) (265+6*F n) := by
  have hw := built (absorb hs)
  refine ⟨mountain (increments F),valid_land hw,summit_pass hw,reference hw,
    fun ht => fixed_outcome hw (oscillating ht),?_⟩
  intro n hn
  have h := sandwich (absorb hs) (by omega : 32 ≤ n)
  rw [budget hm le_rfl hn,budget hm (by norm_num) hn] at h
  exact h

end Route
end Waves
end Detours
