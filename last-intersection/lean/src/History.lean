import Growth
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
variable {P Q Y : Block} {Dly : Block → ℕ} {x y zed : Tape} {F : Finset Block}

def one : Block := ⟨1,fun _ => true,by decide⟩

def first (R : Set ℕ+) (Dly : Block → ℕ) : Book R Dly where
  words := {one}
  last := one
  mem := Finset.mem_singleton_self _
  biggest := by
    intro P e
    rw [Finset.mem_singleton.mp e]
  together := by
    intro P e Q f _
    rw [Finset.mem_singleton.mp e,Finset.mem_singleton.mp f]
    exact itself _ _
  supported := by
    intro P e i a _
    rw [Finset.mem_singleton.mp e] at a
    change i < 1 at a
    exact Or.inl (by omega)

noncomputable def book (w : estimate R Dly) : ℕ → Book R Dly
  | 0 => first R Dly
  | n+1 => (advance w (book w n)).choose

variable (w : estimate R Dly)

theorem next_stage (n : ℕ) :
    (book w n).words ⊆ (book w (n+1)).words ∧
    (book w n).last.size < (book w (n+1)).last.size :=
  (advance w (book w n)).choose_spec

theorem long (n : ℕ) : n < (book w n).last.size := by
  induction n with
  | zero => exact (book w 0).last.big
  | succ n ih => exact lt_of_le_of_lt ih (next_stage w n).2

theorem present (h : n ≤ m) : (book w n).last ∈ (book w m).words := by
  induction m, h using Nat.le_induction with
  | base => exact (book w n).mem
  | succ m _ ih => exact (next_stage w m).1 ih

theorem earlier (h : n ≤ m) : carries Dly (book w n).last (book w m).last :=
  (book w m).together _ (present w h) _ (book w m).mem ((book w m).biggest _ (present w h))

noncomputable def reading : Tape := fun i => (book w i).last.word i

theorem stable (h : i < (book w n).last.size) : reading w i = (book w n).last.word i := by
  have p := (earlier w (le_max_left i n)).head i (long w i)
  have q := (earlier w (le_max_right i n)).head i h
  exact p.symm.trans q

theorem reading_zero : reading w 0 = true := rfl

theorem reading_allowed (i : ℕ+) (h : reading w i.val = true) : i ∈ R := by
  have v := (book w i.val).supported _ (book w i.val).mem i.val (long w i.val) h
  rw [zero_add] at v
  exact nonzero v

end Feedback

#print axioms Feedback.next_stage
#print axioms Feedback.long
#print axioms Feedback.present
#print axioms Feedback.earlier
#print axioms Feedback.stable
#print axioms Feedback.reading_zero
#print axioms Feedback.reading_allowed
