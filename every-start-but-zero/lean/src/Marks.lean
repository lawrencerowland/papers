import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Basic
/- Two disjoint columns. The exchange of red and blue is
   literal, with an unmarked slot fixed by the exchange. -/
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

inductive Mark where
  | blank
  | red
  | blue
  deriving DecidableEq

open Mark

def flip : Mark → Mark
  | blank => blank
  | red => blue
  | blue => red

theorem twice (c : Mark) : flip (flip c) = c := by cases c <;> rfl
theorem no_fixed_red (c : Mark) : c = red → flip c ≠ red := by rintro rfl;decide

def side (e : Bool) (c : Mark) := if e then flip c else c

theorem other (e : Bool) (c : Mark) : side e (flip c) = side (!e) c := by
  cases e <;> simp [side,twice]

def width : ℕ → ℕ
  | 0 => 1
  | n+1 => 5 * width n

theorem wid (n : ℕ) : n < width n := by
  induction n with
  | zero => exact Nat.lt_succ_self _
  | succ n ih => rw [width];omega

theorem pos (n : ℕ) : 0 < width n := lt_of_le_of_lt (Nat.zero_le _) (wid n)

theorem growing (e : n ≤ m) : width n ≤ width m := by
  induction e with
  | refl => exact le_rfl
  | step _ ih => rw [width];omega

def slot (n : ℕ) := (Nat.unpair n).1

theorem often (i k : ℕ) : ∃ n, k ≤ n ∧ slot n = i := by
  refine ⟨Nat.pair i k,Nat.right_le_pair i k,?_⟩
  rw [slot,Nat.unpair_pair]

abbrev Row := ℕ → Mark
structure Stage where
  plain : Row
  changed : ℕ → Row

def zeroes : Stage := ⟨fun _ => blank,fun _ _ => red⟩

def writeFive (n : ℕ) (w : Stage) (t : ℕ) : Mark :=
  if t / width n = 0 then w.plain (t % width n)
  else side (decide (3 ≤ t / width n)) (w.changed (slot n) (t % width n))

def rearrange (n : ℕ) (w : Stage) (a t : ℕ) : Mark :=
  if a = 0 then if t = 0 then red else flip (writeFive n w t)
  else if a / width n = t / width n then w.changed (a % width n) (t % width n)
  else writeFive n w t

def stage : ℕ → Stage
  | 0 => zeroes
  | n+1 => ⟨writeFive n (stage n),rearrange n (stage n)⟩

def W (n : ℕ) := (stage n).plain
def V (n : ℕ) := (stage n).changed

theorem formula (n t : ℕ) : W (n+1) t =
    if t / width n = 0 then W n (t % width n)
    else side (decide (3 ≤ t / width n)) (V n (slot n) (t % width n)) := by rfl

theorem modif (n a t : ℕ) : V (n+1) a t =
    if a = 0 then if t = 0 then red else flip (W (n+1) t)
    else if a / width n = t / width n then V n (a % width n) (t % width n)
    else W (n+1) t := by rfl

theorem initial (p : t < width n) : W (n+1) t = W n t := by
  rw [formula,Nat.div_eq_of_lt p,if_pos rfl,Nat.mod_eq_of_lt p]

theorem start (n : ℕ) : W n 0 = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [initial (pos n),ih]

theorem growV (a0 : 0 < a) (e : a < width n) (p : t < width n) :
    V (n+1) a t = V n a t := by
  rw [modif,if_neg a0.ne',Nat.div_eq_of_lt e,Nat.div_eq_of_lt p,if_pos rfl,
      Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt p]

theorem origin (p : t < width n) : V n 0 t = if t = 0 then red else flip (W n t) := by
  cases n with
  | zero =>
    rw [width] at p
    have : t = 0 := by omega
    rw [this,if_pos rfl]
    rfl
  | succ n => rw [modif,if_pos rfl]


end DayZero

#print axioms DayZero.twice
#print axioms DayZero.no_fixed_red
#print axioms DayZero.other
#print axioms DayZero.wid
#print axioms DayZero.pos
#print axioms DayZero.growing
#print axioms DayZero.often
#print axioms DayZero.formula
#print axioms DayZero.modif
#print axioms DayZero.initial
#print axioms DayZero.start
#print axioms DayZero.growV
#print axioms DayZero.origin
