import SecondLook

namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

/- k is the operator depth. These bounds concern the actual population
   at the point under test in the language on people. -/
def allowance (m e h : Nat) : Nat → Nat
  | 0 => 2
  | 1 => if h = 0 then min e (2^m-1) + 2
         else max (min e (2^m-1) + 3) (min (e+h) (2^m) + 1)
  | 2 => if h ≤ 2^m then ceiling m e h else min (e+h) (2^m+2^m) + 1
  | _+3 => ceiling m e h

def fits (m e h k : Nat) (q : Phrase) := limits m e h q ∧ depth q ≤ k

theorem patterns (m : Nat) : 2^m-1 + 1 = 2^m :=
  Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos 1))

theorem noEssence (m e : Nat) : ceiling m e 0 = min e (2^m-1) + 2 := by
  change min e (min (2^m-1) (2^m-1+(2^m-1+1))) + 2 = _
  rw [Nat.min_eq_left (Nat.le_add_right _ _)]

theorem paid {m e h : Nat} (a : limits m e h q) : cost q ≤ e+h := by
  rw [sumCost]
  exact Nat.add_le_add a.2.1 a.2.2

theorem oneUpper (em : EM) (a : fits m e h 1 q) (z : ∃ N, short N q) :
    short (allowance m e h 1) q := by
  change short (if h = 0 then min e (2^m-1) + 2
    else max (min e (2^m-1) + 3) (min (e+h) (2^m) + 1)) q
  rcases Nat.eq_or_lt_of_le (Nat.zero_le h) with d | d
  · subst h
    rw [if_pos rfl,← noEssence]
    exact (leastBound em m e 0).1 q a.1 z
  rw [if_neg (Nat.ne_of_gt d)]
  obtain ⟨r,s,l,g,b,v⟩ := (smallTest em a.1.1).mp z
  have j : withinDepth m 1 q := ⟨a.1.1,a.2⟩
  have repeatCase : s ≠ r.chosen → r.more s ∨ active r q →
      short (min e (2^m-1) + 3) q := by
    intro n o
    rw [← Nat.add_min_add_right]
    have t : 2^m-1+3 = 2^m+2 := congrArg (fun x => x+2) (patterns m)
    rw [t]
    exact repeatStart em l g b j v n o a.1.2.1
  rcases em (r.more s) with w|w
  · have n : s ≠ r.chosen := fun u => (l.only _ l.chosen g).2 (u ▸ w)
    exact relax (repeatCase n (.inl w)) (Nat.le_max_left _ _)
  rcases savingOrActive em l g b a.1.1 v with y | ⟨n,o⟩
  · apply relax _ (Nat.le_max_right _ _)
    rw [← Nat.add_min_add_right]
    exact smallerSize (relax y (Nat.succ_le_succ (paid a.1))) (onceUpper em l g b j v w)
  · exact relax (repeatCase n (.inr o)) (Nat.le_max_left _ _)

theorem twoUpper (em : EM) (a : fits m e h 2 q) (z : ∃ N, short N q) :
    short (allowance m e h 2) q := by
  change short (if h ≤ 2^m then ceiling m e h else min (e+h) (2^m+2^m) + 1) q
  rcases Nat.lt_or_ge (2^m) h with d | d
  · rw [if_neg (Nat.not_le_of_lt d),← Nat.add_min_add_right]
    have p := (smallTest em a.1.1).mp z
    have y := smallOfPoint em a.1.1 p
    rw [Nat.pow_succ,Nat.mul_two] at y
    apply smallerSize _ y
    obtain ⟨r,s,l,g,b,v⟩ := p
    rcases savingOrActive em l g b a.1.1 v with u | ⟨n,o⟩
    · exact relax u (Nat.succ_le_succ (paid a.1))
    · apply relax (repeatWitnesses em l g b ⟨a.1.1,a.2⟩ v n o)
      rw [← Nat.add_assoc,Nat.add_comm e h]
      exact Nat.succ_le_succ (Nat.add_le_add d a.1.2.1)
  · rw [if_pos d]
    exact (leastBound em m e h).1 q a.1 z

theorem depthUpper (em : EM) (a : fits m e h k q) (z : ∃ N, short N q) :
    short (allowance m e h k) q := by
  match k with
  | 0 => exact zeroUpper em ⟨a.1.1,a.2⟩ ((smallTest em a.1.1).mp z)
  | 1 => exact oneUpper em a z
  | 2 => exact twoUpper em a z
  | k+3 => exact (leastBound em m e h).1 q a.1 z

end Cell

#print axioms Cell.allowance
#print axioms Cell.fits
#print axioms Cell.patterns
#print axioms Cell.noEssence
#print axioms Cell.paid
#print axioms Cell.oneUpper
#print axioms Cell.twoUpper
#print axioms Cell.depthUpper
