import Tracks
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! Variable-radix addresses. Lean level 0 corresponds to the
    first level of the written construction. -/
namespace Blue
noncomputable section
open Classical

structure Label where
  flag : Bool
  bits : Word

namespace Label

def dual (x : Label) : Label := ⟨!x.flag,fun i => !(x.bits i)⟩
def solid (b : Bool) : Label := ⟨b,fun _ => b⟩
def root (s : Word) : Label := ⟨true,s⟩
def zero : Label := root (fun _ => false)

def Match (k : ℕ) (x y : Label) : Prop := x.flag = y.flag ∧ ∀ i < k, x.bits i = y.bits i

theorem match_refl (k : ℕ) (x : Label) : Match k x x := ⟨rfl,fun _ _ => rfl⟩
theorem dual_dual (x : Label) : dual (dual x) = x := by cases x; simp [dual]
theorem solid_dual (c : Bool) : solid (!c) = dual (solid c) := rfl

abbrev Code (k : ℕ) := Bool × (Fin k → Bool)

def size (k : ℕ) := Fintype.card (Code k)
def enum (k : ℕ) := Fintype.equivFin (Code k)

def decode (k a : ℕ) : Label :=
  if h : a < size k then
    let q := (enum k).symm ⟨a,h⟩
    ⟨q.1,fun i => if u : i < k then q.2 ⟨i,u⟩ else false⟩
  else zero

theorem decoded (k : ℕ) (x : Label) : ∃ a < size k, Match k (decode k a) x := by
  let c : Code k := (x.flag, fun i => x.bits i.val)
  let a := (enum k) c
  have h : a.val < size k := a.isLt
  refine ⟨a.val,h,?_⟩
  simp only [decode,dif_pos h,Fin.eta,show (enum k).symm a = c from (enum k).symm_apply_apply c]
  exact ⟨rfl,fun i b => by simp [b,c]⟩

def other (u : Bool) (x : Label) := if u then dual x else x

theorem reach (k : ℕ) (u : Bool) (x : Label) :
    ∃ a < size k, Match k (other u (decode k a)) x := by
  cases u
  · exact decoded k x
  · obtain ⟨a,l,h,q⟩ := decoded k (dual x)
    refine ⟨a,l,?_,?_⟩
    · change (!(decode k a).flag) = x.flag
      simp [h,dual]
    · intro i e
      change (!(decode k a).bits i) = x.bits i
      rw [q i e]
      simp [dual]

/-- The first slot keeps the parent. The second reads a bit. The other
slots run through the list of labels, with a choice of sign. -/
def child (k R q : ℕ) (x : Label) : Label :=
  if q = 0 then x else if q = 1 then solid (x.bits k)
  else other x.flag (decode k ((q-2)/R))

theorem lower {k : ℕ} (R q : ℕ) {x y : Label} (h : Match (k+1) x y) :
    Match k (child k R q x) (child k R q y) := by
  by_cases p : q = 0
  · simp only [child,p,if_true]
    exact ⟨h.1,fun i l => h.2 i (by omega)⟩
  simp only [child,if_neg p,h.1,h.2 k (by omega)]
  exact match_refl _ _

theorem opposite (k R q : ℕ) (x : Label) :
    child k R q (dual x) = dual (child k R q x) := by
  by_cases p : q = 0
  · simp [child,p]
  by_cases e : q = 1
  · simp [child,e,solid_dual,dual,solid]
  simp only [child,if_neg p,if_neg e]
  cases x with
  | mk f w => cases f <;> simp [dual,other]

end Label
open Label

structure Scale where
  p : ℕ → ℕ
  run : ℕ → ℕ
  base : p 0 = 2
  pos : ∀ k, 0 < run k
  next : ∀ k, p (k+1) = p k * (2 + size k * run k)

namespace Scale
def many (D : Scale) (k : ℕ) := 2 + size k * D.run k
def digit (D : Scale) (k t : ℕ) := t / D.p k % D.many k
def region (D : Scale) (k t : ℕ) := D.p k ≤ t ∧ t < 2*D.p k
def level (D : Scale) (k t : ℕ) := D.p k ∣ t ∧ ¬D.p (k+1) ∣ t
variable (D : Scale) {k t r n i j : ℕ}

theorem factor (k : ℕ) : 2 ≤ D.many k := Nat.le_add_right _ _
theorem positive (k : ℕ) : 0 < D.p k := by
  induction k with
  | zero => rw [D.base]; decide
  | succ k ih => rw [D.next]; exact Nat.mul_pos ih (lt_of_lt_of_le (by decide : 0 < 2) (D.factor k))

theorem longer (k : ℕ) : 2 * D.p k ≤ D.p (k+1) := by
  rw [D.next,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (D.factor k)

theorem strict : StrictMono D.p := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := D.positive k
  have := D.longer k
  omega

theorem divides (h : i ≤ j) : D.p i ∣ D.p j := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => rw [D.next]; exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

theorem even (k : ℕ) : 2 ∣ D.p k := D.base ▸ D.divides (Nat.zero_le k)

theorem small_digit (l : t < D.p k) : D.digit k t = 0 := by
  simp [digit,Nat.div_eq_of_lt l]

theorem step_digit (l : t < D.p (k+1)) : D.digit k t = t / D.p k := by
  rw [digit,Nat.mod_eq_of_lt]
  apply Nat.div_lt_of_lt_mul
  exact (D.next k) ▸ l

theorem is_second (w : D.region k t) : D.digit k t = 1 := by
  rw [D.step_digit (lt_of_lt_of_le w.2 (D.longer k))]
  exact Nat.div_eq_of_lt_le (by simpa using w.1) w.2

theorem digit_shift (h : D.p (k+1) ∣ r) (t : ℕ) :
    D.digit k (r+t) = D.digit k t := by
  obtain ⟨a,e⟩ := h
  rw [D.next] at e
  rw [digit,digit,e,Nat.mul_assoc,Nat.add_comm,Nat.add_mul_div_left _ _ (D.positive k)]
  exact Nat.add_mul_mod_self_left _ _ _

theorem level_shift (l : k < j) (h : D.p j ∣ r) :
    D.level k (r+t) ↔ D.level k t := by
  have a := Nat.dvd_trans (D.divides l.le) h
  have b := Nat.dvd_trans (D.divides l) h
  simp only [level,Nat.dvd_add_right a,Nat.dvd_add_right b]

theorem which (h : 0 < t) (b : D.p i ∣ t) : ∃ k ≥ i, D.level k t := by
  have e : ∃ n, ¬D.p n ∣ t := by
    refine ⟨t+1,fun q => ?_⟩
    have := D.strict.id_le (t+1)
    have := Nat.le_of_dvd h q
    omega
  have a : i < Nat.find e := by
    by_contra! l
    exact Nat.find_spec e (Nat.dvd_trans (D.divides l) b)
  refine ⟨Nat.find e - 1, by omega, ?_, ?_⟩
  · exact not_not.mp (Nat.find_min e (by omega))
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find e)]
    exact Nat.find_spec e

theorem unique (a : D.level i t) (b : D.level j t) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (a.2 (Nat.dvd_trans (D.divides lt) b.1)).elim
  · exact eq
  · exact (b.2 (Nat.dvd_trans (D.divides gt) a.1)).elim

theorem under (l : D.level i t) (p : t < D.p k) : i < k := by
  by_contra! h
  have b : t > 0 := Nat.pos_of_ne_zero (by intro e; exact l.2 (by rw [e]; simp))
  exact not_le_of_gt p ((D.strict.monotone h).trans (Nat.le_of_dvd b l.1))

end Scale
end
end Blue

#print axioms Blue.Label.match_refl
#print axioms Blue.Label.dual_dual
#print axioms Blue.Label.solid_dual
#print axioms Blue.Label.decoded
#print axioms Blue.Label.reach
#print axioms Blue.Label.lower
#print axioms Blue.Label.opposite
#print axioms Blue.Scale.factor
#print axioms Blue.Scale.positive
#print axioms Blue.Scale.longer
#print axioms Blue.Scale.strict
#print axioms Blue.Scale.divides
#print axioms Blue.Scale.even
#print axioms Blue.Scale.small_digit
#print axioms Blue.Scale.step_digit
#print axioms Blue.Scale.is_second
#print axioms Blue.Scale.digit_shift
#print axioms Blue.Scale.level_shift
#print axioms Blue.Scale.which
#print axioms Blue.Scale.unique
#print axioms Blue.Scale.under
