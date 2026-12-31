import PinComplexity
/-! For every d, eventually the d-th power of the factor count is at most n^(d+1). -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {s v : Dressed} {i j n k r d t u : ℕ} {g h a b : Hue}
variable {F : RowLabel → RowLabel}

theorem log_cost (h : 0 < d) (a : 7*d*(7*d) ≤ k) :
    (k+1+4+2*(k.sqrt+1))*d ≤ k*(d+1) := by
  have z : 7*d ≤ k.sqrt := le_of_not_gt fun l => a.not_lt (Nat.sqrt_lt.mp l)
  have v : 7+2*k.sqrt ≤ 7*k.sqrt := by omega
  have e := (Nat.mul_le_mul_right d v).trans
    (show 7*k.sqrt*d ≤ k from (show 7*k.sqrt*d = (7*d)*k.sqrt by ring).le.trans
      ((Nat.mul_le_mul_right _ z).trans (Nat.sqrt_le k)))
  calc
    _ = k*d + (7+2*k.sqrt)*d := by ring
    _ ≤ k*d + k := Nat.add_le_add_left e _
    _ = _ := by ring

theorem low_growth (h : 0 < d) (u : 2^(7*d*(7*d)) ≤ n) :
    (numberSeen pinWord n)^d ≤ n^(d+1) := by
  have w := Nat.log_mono_right (b:=2) u
  rw [Nat.log_pow (by decide : 1 < 2)] at w
  let k := Nat.log 2 n
  have a : k+1 ≤ (k.sqrt+1)*(k.sqrt+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have s := count_windows (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le a
  calc
    _ ≤ (2^(k+1+4+2*(k.sqrt+1)))^d := Nat.pow_le_pow_left s _
    _ ≤ (2^k)^(d+1) := by
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (log_cost h w)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _
      ((pow_pos (by decide : 0 < 2) _).trans_le u).ne') _
end
end Lens

#print axioms Lens.log_cost
#print axioms Lens.low_growth
