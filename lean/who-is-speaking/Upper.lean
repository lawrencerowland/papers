import Bill

/- k + 1 is the number of unflagged bit patterns. Writing the cap as
   a residual cost plus two keeps subtraction out of the proofs. -/
namespace Cell
open Plan Preimage
variable {m e h k : Nat} {q : Phrase}

def exCost : Phrase → Nat
  | .yes | .atom _ | .bearer | .necessary => 0
  | .both d f => exCost d + exCost f
  | .existsNow d => exCost d + 1
  | .oppositeOf d | .positive d | .can d | .essence d => exCost d

theorem sumCost (d : Phrase) : cost d = exCost d + essCost d := by
  induction d with
  | yes | atom _ | bearer | necessary => rfl
  | oppositeOf _ h | can _ h | positive _ h => exact h
  | existsNow _ h => rw [cost,exCost,essCost,h,Nat.add_right_comm]
  | essence _ h => rw [cost,exCost,essCost,h,Nat.add_assoc]
  | both _ _ h g =>
    rw [cost,exCost,essCost,h,g,Nat.add_assoc,Nat.add_left_comm (essCost _),Nat.add_assoc]

def limits (m e h : Nat) (d : Phrase) := uses m d ∧ exCost d ≤ e ∧ essCost d ≤ h

def quota (k e h : Nat) := min (e+h) (min (k+h) (k+(k+1)))

theorem relax {a b : Nat} (w : short a q) (z : a ≤ b) : short b q := by
  obtain ⟨D,I,A,P,V,i,x,l,g,d,c,h,s,p⟩ := w
  exact ⟨D,I,A,P,V,i,x,l,g,d,c,h,s,Nat.le_trans p z⟩

theorem smallerBound {a b : Nat} (y : short (a+2) q) (z : short (b+2) q) :
    short (min a b + 2) q := by
  rcases Nat.le_total a b with w|w
  · rw [Nat.min_eq_left w]
    exact y
  · rw [Nat.min_eq_right w]
    exact z

theorem jointUpper (em : EM) (s : 2^m = k+1) (a : limits m e h q)
    (w : ∃ u, short u q) : short (quota k e h + 2) q := by
  have p := (smallTest em a.1).mp w
  apply smallerBound
  · refine relax ((linear em q).mp w) ?_
    rw [sumCost]
    exact Nat.add_le_add (Nat.add_le_add a.2.1 a.2.2) (Nat.le_refl _)
  apply smallerBound
  · refine relax (countBound em a.1 p) ?_
    rw [s,Nat.add_right_comm k h 2]
    exact Nat.add_le_add_left a.2.2 (k+2)
  · have v := smallOfPoint em a.1 p
    rw [Nat.pow_succ,Nat.mul_two,s,Nat.add_right_comm k 1] at v
    exact v

end Cell

#print axioms Cell.exCost
#print axioms Cell.sumCost
#print axioms Cell.limits
#print axioms Cell.quota
#print axioms Cell.relax
#print axioms Cell.smallerBound
#print axioms Cell.jointUpper
