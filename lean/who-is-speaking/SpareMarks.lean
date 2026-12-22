import Extension

/- Prevent unused mark patterns from weakening the lower bound.
   Fill the remaining types once with existential calls, then in a
   separate argument fill them via the bearer. Depth stays at most two
   if it was already at most two. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat}

theorem fill (em : EM) (u : b ≤ a+1) (x : rendition m a b e h k)
    (j : 2 ≤ k) (d : Nat) :
    rendition m (a+d) b (e+d) h k ∧ rendition m (a+d) b e (h+d) k := by
  induction d with
  | zero => exact ⟨x,x⟩
  | succ d ih =>
    have w := Nat.le_trans u (Nat.succ_le_succ (Nat.le_add_right a d))
    exact ⟨(extended em w ih.1 j).1,(extended em w ih.2 j).2⟩

theorem lastIndex (n : a < 2^m) :
    ∃ d, a+d+1 = 2^m := by
  have v := Nat.le_of_succ_le_succ (Nat.le_trans n (Nat.le_of_eq (patterns m).symm))
  exact ⟨(2^m-1)-a,by rw [Nat.add_sub_of_le v,patterns]⟩

theorem requiredEss (em : EM) (n : a < 2^m) (u : b ≤ a+1)
    (x : rendition m a b e h k) : b ≤ h := by
  obtain ⟨d,s⟩ := lastIndex n
  have y := (fill em u (relaxDepth x (Nat.le_add_right k 2)) (Nat.le_add_left 2 k) d).1
  obtain ⟨p,c,f⟩ := y
  have t := countBound em c.1.1 ((smallTest em c.1.1).mp
    ⟨_,(sameSizes f).mpr (constructed em m 0 b (a+d))⟩)
  have g : a+d < 2^m := Nat.le_of_eq s
  have w := amountNeeded em 0 b (a+d) g ((sameSizes f).mp t)
  have r := Nat.le_trans u (Nat.succ_le_succ (Nat.le_add_right a d))
  rw [amount,Nat.min_eq_right r,Nat.add_right_comm (a+d) b 2,← s] at w
  exact Nat.le_trans (Nat.le_of_add_le_add_left w) c.1.2.2

theorem surcharge (em : EM) (n : a < 2^m) (u : b ≤ a+1)
    (x : rendition m a b e h 2) (z : e+1 < b) : a+b < e+h := by
  have t := requiredCost em n u x
  have p : a+1 < h := by
    apply Nat.lt_of_not_ge
    intro v
    have l := Nat.le_trans t (Nat.add_le_add_left v e)
    rw [Nat.add_comm e (a+1),Nat.add_assoc,Nat.add_comm 1 e] at l
    exact Nat.not_le_of_lt z (Nat.le_of_add_le_add_left l)
  obtain ⟨d,s⟩ := lastIndex n
  have y := (fill em u x (Nat.le_refl _) d).2
  have r := Nat.le_trans u (Nat.succ_le_succ (Nat.le_add_right a d))
  have g : 2^m < h+d := by
    rw [← s,Nat.add_right_comm a d]
    exact Nat.add_lt_add_right p _
  have w := requiredRoom em (Nat.le_of_eq s) r y
  rw [twoFormula,if_neg (Nat.not_le_of_lt g)] at w
  have v := Nat.le_of_succ_le_succ (Nat.le_trans w (Nat.min_le_left _ _))
  change a+d+b+1 ≤ e+(h+d) at v
  rw [Nat.add_right_comm a d b,Nat.add_right_comm (a+b) d 1,← Nat.add_assoc e h] at v
  exact Nat.le_of_add_le_add_right v

end Cell

#print axioms Cell.fill
#print axioms Cell.lastIndex
#print axioms Cell.requiredEss
#print axioms Cell.surcharge
