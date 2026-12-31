import GridAnswer
/-! Finite digit machines read from the most significant digit. Padding with leading zeros leaves the initial state unchanged. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}

def digitAction (b : ℕ) (A : ℕ → Q → Q) : ℕ → ℕ → Q → Q
  | 0,_ => id
  | n+1,t => A (t%b) ∘ digitAction b A n (t/b)

structure Reader (Q : Type) where
  base : ℕ
  large : 1 < base
  scan : ℕ → ℕ → Q → Q
  nil : ∀ t, scan 0 t = id
  join : ∀ n m t i, i < base^n →
      scan (n+m) (base^n*t+i) = scan n i ∘ scan m t

theorem digit_split (a : 1 < b) (A : ℕ → Q → Q) (n m t i : ℕ) (l : i < b^n) :
    digitAction b A (n+m) (b^n*t+i) = digitAction b A n i ∘ digitAction b A m t := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero] at l
    have q : i = 0 := by omega
    simp [q,digitAction]
  | succ n ih =>
    have z : 0 < b := by omega
    have e : i/b < b^n := (Nat.div_lt_iff_lt_mul z).mpr (by rwa [pow_succ] at l)
    rw [Nat.succ_add,pow_succ',Nat.mul_assoc,digitAction,Nat.mul_add_mod,
      Nat.mul_add_div z,ih _ e,digitAction]
    rfl

def normalReader (a : 1 < b) (A : ℕ → Q → Q) : Reader Q :=
  ⟨b,a,digitAction b A,fun _ => rfl,digit_split a A⟩

def firstState (D : Reader Q) (x : Q) := ∀ n, D.scan n 0 x = x
def pass (D : Reader Q) (x : Q) : ℕ → Q := fun n => D.scan n n x
def readerWord (D : Reader Q) (x : Q) (o : Q → Bool) := o ∘ pass D x

variable {D : Reader Q}

theorem zero_start (a : 1 < b) (h : A 0 x = x) : firstState (normalReader a A) x := by
  intro n
  change digitAction b A n 0 x = x
  induction n with
  | zero => rfl
  | succ n ih => simp only [digitAction,Nat.zero_mod,Nat.zero_div,comp_apply,ih,h]

theorem scan_padding (a : firstState D x) (l : i < D.base^n) (w : n ≤ m) :
    D.scan m i x = D.scan n i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le w
  have e := D.join n j 0 i l
  simp only [mul_zero,zero_add] at e
  rw [e,comp_apply,a]

theorem read_short (a : firstState D x) (l : i < D.base^n) :
    pass D x i = D.scan n i x := by
  rcases le_total n i with h|h
  · exact scan_padding a l h
  exact (scan_padding a (Nat.lt_pow_self D.large _) h).symm

theorem aligned_read (a : firstState D x) (l : i < D.base^n) (t : ℕ) :
    pass D x (D.base^n*t+i) = D.scan n i (pass D x t) := by
  have g := Nat.mul_le_mul_left (D.base^n) (Nat.lt_pow_self D.large t)
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at g
  rw [read_short a (show D.base^n*t+i < D.base^(n+t) by rw [pow_add];omega),D.join _ _ _ _ l]
  rfl
end
end Lens

#print axioms Lens.digit_split
#print axioms Lens.zero_start
#print axioms Lens.scan_padding
#print axioms Lens.read_short
#print axioms Lens.aligned_read
