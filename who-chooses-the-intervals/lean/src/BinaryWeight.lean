import Mathlib.Data.Fintype.Fin
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Function Set
open scoped BigOperators
namespace BinaryDays
variable {a b c d i j k l m n r t u v : ℕ} {A H : Set ℕ}

/- Count the ones in base two. -/
def weight (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n%2 + weight (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

def red := {n : ℕ | weight n % 2 = 1}

theorem zero : weight 0 = 0 := by rw [weight];simp

theorem one : weight 1 = 1 := by rw [weight]; simp [zero]

theorem count (n : ℕ) : weight n = n%2 + weight (n/2) := by
  by_cases h : n = 0
  · simp [h]
  rw [weight,dif_neg h]

theorem grow (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n h => rw [pow_succ];omega

theorem join (h : a < 2^m) (b : ℕ) :
    weight (a+2^m*b) = weight a + weight b := by
  induction m generalizing a with
  | zero =>
    have : a = 0 := by rw [pow_zero] at h;omega
    simp [this,zero]
  | succ m ih =>
    rw [pow_succ] at h ⊢
    rw [Nat.mul_right_comm (2^m) 2 b]
    rw [count (a+_),count a]
    have q : a+2^m*b*2 = a + 2*(2^m*b) := by ring
    rw [q,show (a+2*(2^m*b))%2 = a%2 by omega,
      show (a+2*(2^m*b))/2 = a/2+2^m*b by omega,
      ih (a:=a/2) (by omega),Nat.add_assoc]

theorem multiple (m b : ℕ) : weight (2^m*b) = weight b := by
  simpa only [zero,Nat.zero_add] using join (m:=m) (a:=0) (by positivity) b

theorem complement (h : a < 2^m) :
    weight a + weight (2^m-1-a) = m := by
  induction m generalizing a with
  | zero =>
    have : a = 0 := by rw [pow_zero] at h;omega
    simp [this,zero]
  | succ m ih =>
    rw [pow_succ] at h ⊢
    rw [count a,count (2^m*2-1-a),
      show (2^m*2-1-a)/2 = 2^m-1-a/2 by omega]
    have := ih (a:=a/2) (by omega)
    omega

/- The complementary low and high blocks in k(2^m-1).
   Compare Bucci, Hindman, Puzynina and Zamboni, Lemma 3.2. -/
theorem repeated (h : 0 < k) (p : k ≤ 2^m) : weight (k*(2^m-1)) = m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have e : (j+1)*(2^m-1) = (2^m-1-j) + 2^m*j := by
    rw [Nat.mul_sub_left_distrib,mul_one,Nat.add_mul,one_mul,Nat.mul_comm j]
    generalize 2^m*j = q
    omega
  rw [e,join (by omega),Nat.add_comm]
  exact complement (by omega)

end BinaryDays

#print axioms BinaryDays.zero
#print axioms BinaryDays.one
#print axioms BinaryDays.count
#print axioms BinaryDays.grow
#print axioms BinaryDays.join
#print axioms BinaryDays.multiple
#print axioms BinaryDays.complement
#print axioms BinaryDays.repeated
