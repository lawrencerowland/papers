import Detours.Tally

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff Classical
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Pattern
open Waves Waves.Route

/-- Number the displayed bands from one. The same square indices
are used by the fixed and increasing requests. -/
def onSquare (w : ℕ → ℕ) (i : ℕ) :=
  if (Nat.sqrt (i+1))^2 = i+1 then w (Nat.sqrt (i+1)) else 0

theorem square_jump (n : ℕ) :
    Nat.sqrt (n+1) = if (Nat.sqrt (n+1))^2 = n+1 then Nat.sqrt n+1 else Nat.sqrt n := by
  have he : Nat.sqrt n ≤ Nat.sqrt (n+1) := Nat.le_sqrt.mpr ((Nat.sqrt_le n).trans (by omega))
  have ha : Nat.sqrt (n+1) ≤ Nat.sqrt n + 1 := by
    have h₁ : n < (Nat.sqrt n+1)*(Nat.sqrt n+1) := Nat.sqrt_lt.mp (by omega)
    have hb := Nat.sqrt_le (n+1)
    nlinarith
  split
  · rename_i h
    nlinarith [Nat.sqrt_le n]
  rename_i h
  have hb := Nat.sqrt_le (n+1)
  have hc : Nat.sqrt (n+1) ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by
    rw [sq] at h
    omega)
  omega

theorem fixed_sum (m n : ℕ) :
    ∑ i ∈ Finset.range n, onSquare (fun _ => m) i = Nat.sqrt n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,onSquare]
    split
    · rename_i h
      rw [show (n+1).sqrt = n.sqrt+1 by simpa only [if_pos h] using square_jump n]
      ring
    rename_i h
    rw [show (n+1).sqrt = n.sqrt by simpa only [if_neg h] using square_jump n, add_zero]

theorem rising_sum (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, onSquare id i = Nat.sqrt n * (Nat.sqrt n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,ih,onSquare]
    split
    · rename_i h
      rw [show (n+1).sqrt = n.sqrt+1 by simpa only [if_pos h] using square_jump n, id_eq]
      ring
    rename_i h
    rw [show (n+1).sqrt = n.sqrt by simpa only [if_neg h] using square_jump n, mul_zero,add_zero]

theorem fixed_request (m : ℕ) : sparse (onSquare fun _ => m) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (by positivity)
  intro a ha
  obtain ⟨k,hk⟩ := exists_nat_gt ((m:ℝ)/a)
  filter_upwards [eventually_ge_atTop (k*k+1)] with n hn
  rw [fixed_sum, Nat.cast_mul,div_lt_iff₀ (by exact_mod_cast (show 0<n by omega))]
  have ht : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hc : (m:ℝ)/a < n.sqrt := hk.trans_le (Nat.cast_le.mpr ht)
  have hx := (div_lt_iff₀ ha).mp hc
  have hz : 0 < (n.sqrt:ℝ) := by exact_mod_cast (Nat.sqrt_pos.mpr (show 0 < n by omega))
  have hb : (n.sqrt:ℝ)*n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  linarith [mul_lt_mul_of_pos_left hx hz,mul_le_mul_of_nonneg_left hb ha.le]

theorem rising_request : ¬ sparse (onSquare id) := by
  intro h
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  let n := (k+1)*(k+1)
  have hn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_mul_self _)
  have hx : ((∑ i ∈ Finset.range n, onSquare id i : ℕ):ℝ)/n < 1/2 := hk n hn.le
  rw [div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))] at hx
  have hb : n ≤ 2*∑ i ∈ Finset.range n, onSquare id i := by
    rw [rising_sum,show n.sqrt = k+1 from Nat.sqrt_eq _]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have ht : (n:ℝ) ≤ 2*((∑ i ∈ Finset.range n, onSquare id i : ℕ):ℝ) := by exact_mod_cast hb
  linarith

end Pattern
end Detours
