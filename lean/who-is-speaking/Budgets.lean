import Upper

namespace Cell
open Preimage Plan
variable {m k e h : Nat}

theorem ordinary (m p r a : Nat) : exCost (requireAll m p r a) = min a p := by
  have b := sumCost (requireAll m p r a)
  rw [(accounts m p r a).2.1,(accounts m p r a).2.2,← Nat.add_assoc] at b
  have j := Nat.add_right_cancel b
  apply Nat.add_right_cancel (m:=a-p)
  rw [Nat.add_comm (min a p),Nat.sub_add_min_cancel]
  exact j.symm

theorem allocate (k e h : Nat) (c : Nat) (x : c ≤ e+h)
    (y : c ≤ k+h) (z : c ≤ k+(k+1)) :
    ∃ a r, a ≤ k ∧ r ≤ a+1 ∧ a+r = c ∧ a-e+r ≤ h := by
  rcases Nat.le_total c k with d | d
  · refine ⟨c,0,d,Nat.zero_le _,Nat.add_zero _,?_⟩
    rw [Nat.add_zero,Nat.sub_le_iff_le_add,Nat.add_comm]
    exact x
  · have f : c-k ≤ k+1 := Nat.sub_le_iff_le_add.mpr
      (by rw [Nat.add_comm];exact z)
    have g : c-k + k = c := Nat.sub_add_cancel d
    refine ⟨k,c-k,Nat.le_refl _,f,(Nat.add_comm _ _).trans g,?_⟩
    rcases Nat.le_total k e with t | t
    · rw [Nat.sub_eq_zero_of_le t,Nat.zero_add,Nat.sub_le_iff_le_add,Nat.add_comm]
      exact y
    · rw [Nat.add_comm,← Nat.add_sub_assoc t,g,Nat.sub_le_iff_le_add,Nat.add_comm]
      exact x

theorem jointLower (em : EM) (s : 2^m = k+1) (e h : Nat) :
    ∃ q, limits m e h q ∧ short (quota k e h + 2) q ∧
      ∀ N, short N q → quota k e h + 2 ≤ N := by
  have z := Nat.min_le_right (e+h) (min (k+h) (k+(k+1)))
  obtain ⟨x,y⟩ := Nat.le_min.mp z
  obtain ⟨a,r,d,w,f,g⟩ := allocate k e h (quota k e h) (Nat.min_le_left _ _) x y
  have n : a < 2^m := by rw [s];exact Nat.lt_succ_of_le d
  have b := exactRequest em e r a n
  rw [amount,Nat.min_eq_right w,f] at b
  refine ⟨requireAll m e r a,⟨(accounts m e r a).1,?_,?_⟩,b⟩
  · rw [ordinary]
    exact Nat.min_le_right _ _
  · rw [(accounts m e r a).2.2,Nat.min_eq_right w]
    exact g

def ceiling (m e h : Nat) := quota (2^m-1) e h + 2

theorem leastBound (em : EM) (m e h : Nat) :
    (∀ q, limits m e h q → (∃ n, short n q) → short (ceiling m e h) q) ∧
    (∃ q, limits m e h q ∧ short (ceiling m e h) q ∧
     ∀ n, short n q → ceiling m e h ≤ n) := by
  have pos : 0 < (2:Nat)^m := Nat.pow_pos (by exact Nat.succ_pos 1)
  have a : 1 ≤ (2:Nat)^m := pos
  have s := (Nat.sub_add_cancel a).symm
  exact ⟨fun _ => jointUpper em s,jointLower em s e h⟩

end Cell

#print axioms Cell.ordinary
#print axioms Cell.allocate
#print axioms Cell.jointLower
#print axioms Cell.ceiling
#print axioms Cell.leastBound
