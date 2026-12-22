import SixDepth

/- Fix the meaning, not merely the minimum room size. Type 0 is
   the questioner. Types 1 through a must be present. Types below b
   must be repeated. Type numbers are distinct while a < 2^m. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat} {p : Phrase}

def rendition (m a b e h k : Nat) :=
  ∃ p, fits m e h k p ∧ synonymous p (requireAll m 0 b a)

theorem relaxDepth (x : rendition m a b e h k) {j : Nat} (w : k ≤ j) :
    rendition m a b e h j := by
  obtain ⟨p,c,d⟩ := x
  exact ⟨p,⟨c.1,Nat.le_trans c.2 w⟩,d⟩

theorem requiredRoom (em : EM) (n : a < 2^m) (u : b ≤ a+1)
    (x : rendition m a b e h k) : a+b+2 ≤ allowance m e h k := by
  obtain ⟨p,c,d⟩ := x
  have t := depthUpper em c ⟨_,(sameSizes d).mpr (constructed em m 0 b a)⟩
  have w := amountNeeded em 0 b a n ((sameSizes d).mp t)
  rw [amount,Nat.min_eq_right u] at w
  exact w

theorem requiredCost (em : EM) (n : a < 2^m) (u : b ≤ a+1)
    (x : rendition m a b e h k) : a+b ≤ e+h := by
  obtain ⟨p,c,d⟩ := x
  have t := (linear em p).mp ⟨_,(sameSizes d).mpr (constructed em m 0 b a)⟩
  have w := amountNeeded em 0 b a n ((sameSizes d).mp t)
  rw [amount,Nat.min_eq_right u] at w
  exact Nat.le_trans (Nat.le_of_add_le_add_right w) (paid c.1)

theorem freePattern (em : EM) (u : b ≤ a+1) (z : synonymous p (requireAll m 0 b a))
    (v : Nat) :
    synonymous (.both p (call v a (paint m (a+1) m))) (requireAll m 0 b (a+1)) := by
  have j : need m b (a+1) = paint m (a+1) m := if_neg (Nat.not_lt_of_ge u)
  rw [← j]
  intro D W M f V i x g
  have c := (z M f V i x g).trans (methodFree em m 0 v b a M f V i x g)
  exact (and_congr c (Iff.rfl (a:=interpret M V (call v a (need m b (a+1))) x i))).trans
    (methodFree em m v 0 b (a+1) M f V i x g)

theorem extended (em : EM) (u : b ≤ a+1) (x : rendition m a b e h k) (j : 2 ≤ k) :
    rendition m (a+1) b (e+1) h k ∧ rendition m (a+1) b e (h+1) k := by
  obtain ⟨p,⟨⟨d,t,y⟩,w⟩,z⟩ := x
  obtain ⟨l,c,s⟩ := paintPlain (a+1) m (Nat.le_refl (m:Nat))
  have v := paintDepth m (a+1) m
  have r : exCost (paint m (a+1) m) = 0 := by
    rw [sumCost,s,Nat.add_zero] at c
    exact c
  constructor
  · refine ⟨.both p (call (a+1) a (paint m (a+1) m)),⟨⟨⟨d,?_⟩,?_,?_⟩,?_⟩,freePattern em u z (a+1)⟩
    · rw [call,if_pos (Nat.lt_succ_self _)]; exact l
    · rw [exCost,call,if_pos (Nat.lt_succ_self _),exCost,r]
      exact Nat.succ_le_succ t
    · rw [essCost,call,if_pos (Nat.lt_succ_self _),essCost,s]; exact y
    · rw [depth,callDepth,if_pos (Nat.lt_succ_self _),v]
      exact Nat.max_le.mpr ⟨w,Nat.le_trans (by decide : 1 ≤ 2) j⟩
  · refine ⟨.both p (call 0 a (paint m (a+1) m)),⟨⟨⟨d,?_⟩,?_,?_⟩,?_⟩,freePattern em u z 0⟩
    · exact (callCost 0 a _ l).1
    · rw [exCost,call,if_neg (Nat.not_lt_zero _)]
      change exCost p + (0 + exCost (paint m (a+1) m)) ≤ e
      rw [r]; exact t
    · rw [essCost,(callCost 0 a _ l).2.2,if_neg (Nat.not_lt_zero _),s]
      exact Nat.succ_le_succ y
    · rw [depth,callDepth,if_neg (Nat.not_lt_zero _),v]
      exact Nat.max_le.mpr ⟨w,j⟩

end Cell

#print axioms Cell.rendition
#print axioms Cell.relaxDepth
#print axioms Cell.requiredRoom
#print axioms Cell.requiredCost
#print axioms Cell.freePattern
#print axioms Cell.extended
