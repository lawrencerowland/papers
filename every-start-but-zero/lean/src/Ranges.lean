import Marks
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

theorem special (e : a < width n) : V n a a = red := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [modif]
    split
    next _ => rfl
    next _ => rw [if_pos rfl,ih (Nat.mod_lt _ (pos n))]

theorem unchanged_start (h : 0 < a) (e : a < width n) : V n a 0 = blank := by
  induction n generalizing a with
  | zero => rw [width] at e;omega
  | succ n ih =>
    by_cases l : a < width n
    · rw [growV h l (pos _),ih h l]
    rw [modif,if_neg h.ne',Nat.zero_div,if_neg,start]
    exact (Nat.div_pos (not_lt.mp l) (pos n)).ne'

theorem plain_stable (p : t < width n) (q : n ≤ m) : W m t = W n t := by
  induction q with
  | refl => rfl
  | step e ih => rw [initial (lt_of_lt_of_le p (growing e)),ih]

theorem variant_stable (h : 0 < a) (p : a < width n) (q : t < width n) (e : n ≤ m) :
    V m a t = V n a t := by
  induction e with
  | refl => rfl
  | step y ih =>
    rw [growV h (lt_of_lt_of_le p (growing y)) (lt_of_lt_of_le q (growing y)),ih]

def diary : Row := fun t => W t t
def edit (a : ℕ) : Row := fun t => V (max a t) a t

theorem diary_agrees (p : t < width n) : diary t = W n t := by
  unfold diary
  exact (plain_stable (wid t) (le_max_left t n)).symm.trans (plain_stable p (le_max_right t n))

theorem edit_agrees (h : 0 < a) (p : a < width n) (q : t < width n) :
    edit a t = V n a t := by
  let b := max a t
  have e : a < width b := lt_of_le_of_lt (le_max_left a t) (wid b)
  have f : t < width b := lt_of_le_of_lt (le_max_right a t) (wid b)
  exact (variant_stable h e f (le_max_left b n)).symm.trans
    (variant_stable h p q (le_max_right b n))

theorem hit (a : ℕ) : edit a a = red := by
  rw [edit,max_self,special (wid _)]

theorem early (h : 0 < a) (e : a < width n) (d : width n ≤ t) (p : t < width m) :
    V m a t = W m t := by
  induction m with
  | zero => rw [width] at p;omega
  | succ m ih =>
    by_cases l : t < width m
    · rw [growV h (by omega) l,initial l,ih l]
    have b : n ≤ m := by
      by_contra y
      have := growing (show m+1 ≤ n by omega)
      omega
    have f := lt_of_lt_of_le e (growing b)
    rw [modif,if_neg h.ne',Nat.div_eq_of_lt f,if_neg]
    exact (Nat.div_pos (not_lt.mp l) (pos m)).ne

theorem eventually_plain (h : 0 < a) (d : width a ≤ t) : edit a t = diary t := by
  have g := wid a
  have l := wid t
  rw [edit_agrees h (show a < width t by omega) l,diary_agrees l,early h g d l]

def plainBlock (n : ℕ) (row : Row) :=
  ∃ e : Bool, (∀ t < width n, row t = side e (W n t)) ∨
    (∃ a < width n, ∀ t < width n, row t = side e (V n a t))

def cut (y : Row) (s : ℕ) : Row := fun t => y (s+t)

theorem slice (y : Row) (s t : ℕ) : cut (cut y s) t = cut y (s+t) := by
  funext i
  simp [cut,Nat.add_assoc]

theorem plain_ok (n : ℕ) : plainBlock n (W n) :=
  ⟨false,Or.inl (fun _ _ => rfl)⟩

theorem altered_ok (p : a < width n) : plainBlock n (V n a) :=
  ⟨false,Or.inr ⟨a,p,fun _ _ => rfl⟩⟩

theorem copy_ok {x y : Row} (p : plainBlock n x) (e : Bool)
    (u : ∀ t < width n, y t = side e (x t)) : plainBlock n y := by
  obtain ⟨d,g⟩ := p
  have f (c : Mark) : side e (side d c) = side (if d then !e else e) c := by
    cases d
    · rfl
    exact other e c
  refine ⟨if d then !e else e,?_⟩
  rcases g with g|⟨a,h,g⟩
  · left
    intro t v
    rw [u t v,g t v,f]
  · right
    refine ⟨a,h,fun t v => ?_⟩
    rw [u t v,g t v,f]

end DayZero

#print axioms DayZero.special
#print axioms DayZero.unchanged_start
#print axioms DayZero.plain_stable
#print axioms DayZero.variant_stable
#print axioms DayZero.diary_agrees
#print axioms DayZero.edit_agrees
#print axioms DayZero.hit
#print axioms DayZero.early
#print axioms DayZero.eventually_plain
#print axioms DayZero.slice
#print axioms DayZero.plain_ok
#print axioms DayZero.altered_ok
#print axioms DayZero.copy_ok
