import AllFrames
import NoBearer

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

open TheoremIV

theorem decideSix (em : EM) (b : uses m d) :
    general d ↔ onTable m d := (transfer em d).trans (exactTest em d b)

theorem fullProperty (em : EM) :
    (∀ q, general q → ∃ N, atSize N q) ↔ ¬somewhere := by
  rw [← finiteProperty em]
  constructor
  · intro h q t
    obtain ⟨N,v⟩ := h q ((transfer em _).mpr t)
    exact ⟨N,(boundedTransfer em _ _).mp v⟩
  · intro h q t
    obtain ⟨N,v⟩ := h q ((transfer em _).mp t)
    exact ⟨N,(boundedTransfer em _ _).mpr v⟩

theorem allSixBound (em : EM) (m e h : Nat) :
    (∀ q, limits m e h q → (∃ n, atSize n q) → atSize (ceiling m e h) q) ∧
    (∃ q, limits m e h q ∧ atSize (ceiling m e h) q ∧
     ∀ n, atSize n q → ceiling m e h ≤ n) := by
  obtain ⟨a,q,b,g,k⟩ := leastBound em m e h
  refine ⟨?_,q,b,(boundedTransfer em _ _).mpr g,fun n t =>
    k n ((boundedTransfer em _ _).mp t)⟩
  rintro w y ⟨n,l⟩
  exact (boundedTransfer em _ _).mpr (a w y ⟨n,(boundedTransfer em _ _).mp l⟩)

def synonymous (p q : Phrase) :=
  ∀ {D W : Type} (M : Model D W), six M →
    ∀ (V : Nat → Property D W) (i : W) (x : D), M.E x i →
    (interpret M V p x i ↔ interpret M V q x i)

theorem anyTwo (em : EM) (w : uses m d) :
    ∃ p, withinDepth m 2 p ∧ synonymous p d := by
  obtain ⟨p,b,h⟩ := forPeople em w
  refine ⟨p,b,?_⟩
  intro D W M t V i x a
  obtain ⟨e,_,g⟩ := forcedFrame em t
  have u := h g V i x a
  rw [e]
  exact u

theorem anyNeedTwo (em : EM) (m : Nat) :
    ¬ ∃ p, withinDepth m 1 p ∧ synonymous p pairOfOthers := by
  rintro ⟨p,b,f⟩
  exact noShorter em m ⟨p,b,fun {_ _ A P} h => f (here A P) h⟩

end Cell

#print axioms Cell.decideSix
#print axioms Cell.fullProperty
#print axioms Cell.allSixBound
#print axioms Cell.synonymous
#print axioms Cell.anyTwo
#print axioms Cell.anyNeedTwo
