import ExactDepth

/- Where can a third layer force a larger minimum? -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

theorem ceilingFormula (m e h : Nat) :
    ceiling m e h = min (e+h+2) (min (2^m+h+1) (2^m+2^m+1)) := by
  have p : ∀ b, (2^m-1)+b+2 = 2^m+b+1 := by
    intro b
    change (2^m-1)+b+1+1 = _
    rw [Nat.add_right_comm _ b 1,patterns]
  rw [ceiling,quota,← Nat.add_min_add_right,← Nat.add_min_add_right,patterns,p,p]

theorem twoFormula (m e h : Nat) : allowance m e h 2 =
    if h ≤ 2^m then ceiling m e h else min (e+h+1) (2^m+2^m+1) := by
  rw [Nat.add_min_add_right]; rfl

def gains (m e h : Nat) := 2^m < h ∧ e+h < 2^m+2^m

theorem lateCap (m e h : Nat) (x : 2^m < h) :
    ceiling m e h = min (e+h+2) (2^m+2^m+1) := by
  rw [ceilingFormula,Nat.min_eq_right
    (Nat.succ_le_succ (Nat.add_le_add_left (Nat.le_of_lt x) (2^m)))]

theorem lastGain (m e h : Nat) (p : gains m e h) :
    allowance m e h 2 = e+h+1 ∧ allowance m e h 3 = e+h+2 := by
  have w := Nat.succ_le_succ p.2
  constructor
  · rw [twoFormula,if_neg (Nat.not_le_of_lt p.1),Nat.min_eq_left (Nat.le_of_succ_le w)]
  · change ceiling m e h = _
    rw [lateCap m e h p.1,Nat.min_eq_left w]

theorem noLastGain (m e h : Nat) (p : ¬gains m e h) :
    allowance m e h 2 = allowance m e h 3 := by
  change allowance m e h 2 = ceiling m e h
  rw [twoFormula]
  rcases Nat.lt_or_ge (2^m) h with u|u
  · have x : 2^m+2^m ≤ e+h := Nat.le_of_not_lt (fun y => p ⟨u,y⟩)
    rw [if_neg (Nat.not_le_of_lt u),lateCap m e h u,Nat.min_eq_right (Nat.succ_le_succ x),
      Nat.min_eq_right (Nat.le_succ_of_le (Nat.succ_le_succ x))]
  · rw [if_pos u]

theorem thirdLayer (m e h : Nat) :
    (allowance m e h 2 < allowance m e h 3 ↔ 2^m < h ∧ e+h < 2^m+2^m) ∧
    allowance m e h 3 ≤ allowance m e h 2 + 1 := by
  have casesGain : gains m e h ∨ ¬gains m e h := by
    rcases Nat.lt_or_ge (2^m) h with a|a
    · rcases Nat.lt_or_ge (e+h) (2^m+2^m) with b|b
      · exact .inl ⟨a,b⟩
      · exact .inr fun j => Nat.not_lt_of_ge b j.2
    · exact .inr fun j => Nat.not_lt_of_ge a j.1
  rcases casesGain with p|p
  · obtain ⟨f,g⟩ := lastGain _ _ _ p
    rw [f,g]
    exact ⟨⟨fun _ => p,fun _ => Nat.lt_succ_self _⟩,Nat.le_refl _⟩
  · rw [noLastGain m e h p]
    exact ⟨⟨fun y => (Nat.lt_irrefl _ y).elim,fun y => (p y).elim⟩,Nat.le_succ _⟩

theorem fourFive : allowance 1 0 3 0 = 2 ∧ allowance 1 0 3 1 = 3 ∧
    allowance 1 0 3 2 = 4 ∧ allowance 1 0 3 3 = 5 := by decide

end Cell

#print axioms Cell.ceilingFormula
#print axioms Cell.twoFormula
#print axioms Cell.gains
#print axioms Cell.lateCap
#print axioms Cell.lastGain
#print axioms Cell.noLastGain
#print axioms Cell.thirdLayer
#print axioms Cell.fourFive
