import SparseRead
/-! Strictly fewer than half the first n readings may be wrong, with a fixed proportional margin after some point. Finite prefix estimates and a failure test without the margin. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {A B : Bank} {i j n k m a b : ℕ} {q : Address}
variable {Y : Type} {R : Bank → ℕ → Y} {y x u : ℕ → Y}
variable {f s : ℕ → ℕ} {D : ℕ → Address}


def mistakes (x y : ℕ → Y) : ℕ → ℕ
  | 0 => 0
  | n+1 => mistakes x y n + if x n = y n then 0 else 1

def belowHalf (x y : ℕ → Y) :=
  ∃ c : ℕ, 0 < c ∧ ∃ m, ∀ n ≥ m, c * (2 * mistakes x y n) + n ≤ c*n

def barelyBelow (x y : ℕ → Y) :=
  ∃ m, ∀ n ≥ m, 2 * mistakes x y n < n

theorem at_most_all (y x : ℕ → Y) (n : ℕ) : mistakes y x n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [mistakes];split <;> omega

theorem estimate_same (y : ℕ → Y) (h : ∀ i, a ≤ i → i < b → u i = x i) :
    mistakes y u b ≤ mistakes y x b + a := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases e : a ≤ n
    · have := ih (fun i g l => h i g (Nat.lt_succ_of_lt l))
      rw [mistakes,mistakes,h _ e (Nat.lt_succ_self _)]
      omega
    exact (at_most_all _ _ _).trans (by omega)

theorem estimate_opposite (y : ℕ → Y) (h : ∀ i, a ≤ i → i < b → u i ≠ x i) :
    b ≤ mistakes y u b + mistakes y x b + a := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases e : a ≤ n
    · have := ih (fun i g l => h i g (Nat.lt_succ_of_lt l))
      have p := h _ e (Nat.lt_succ_self _)
      rw [mistakes,mistakes]
      split
      · next g => rw [if_neg (fun v => p (g.symm.trans v))];omega
      · split <;> omega
    omega

theorem spare_margin {c : ℕ} (e : c * (2 * mistakes y x b) + b ≤ c*b)
    (u : c*(2*a) < b) : 2 * (mistakes y x b + a) < b := by
  by_contra! h
  have w := Nat.mul_le_mul_left c h
  rw [Nat.mul_add 2,Nat.mul_add c] at w
  omega

def estimate (R : Bank → ℕ → Y) (y : ℕ → Y) (b : ℕ) :=
  decide (2 * mistakes y (R allGraph) b < b)

theorem accurate {c : ℕ} (e : c * (2 * mistakes y (R A) b) + b ≤ c*b)
    (w : c*(2*a) < b) (h : ∀ i, a ≤ i → i < b → i ∈ reads R q) :
    estimate R y b = answerAt A q := by
  have r := spare_margin e w
  cases v : answerAt A q
  · have l (i : ℕ) (u : a ≤ i) (f : i < b) : R allGraph i ≠ R A i := by
      intro m
      have t : true = answerAt A q := (h i u f allGraph A).mp m
      rw [v] at t
      contradiction
    have := estimate_opposite (u:=R allGraph) (x:=R A) y l
    simp only [estimate,decide_eq_false_iff_not]
    omega
  · have l (i : ℕ) (u : a ≤ i) (f : i < b) : R allGraph i = R A i :=
      (h i u f _ _).mpr v.symm
    have := estimate_same (u:=R allGraph) (x:=R A) y l
    simp only [estimate,decide_eq_true_iff]
    omega
end
end Lens

#print axioms Lens.at_most_all
#print axioms Lens.estimate_same
#print axioms Lens.estimate_opposite
#print axioms Lens.spare_margin
#print axioms Lens.accurate
