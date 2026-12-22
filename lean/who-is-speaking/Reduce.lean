import Normal

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

open TheoremIV

def onPeople (p q : Phrase) :=
  ∀ {X I : Type} {A : I → SubsetOf X} {P : Rule X I}, Full A P →
    ∀ (V : Nat → Property X I) (i : I) (x : X), A i x →
    (interpret (here A P) V p x i ↔ interpret (here A P) V q x i)

def onPlaces (p q : Phrase) :=
  ∀ {X I : Type} {A : I → SubsetOf X} {P : Policy (Signed A)}, (∀ i, ∃ x, A i x) →
    five (together A) P →
    ∀ (V : Nat → Property Unit (Signed A)) (z : Signed A),
    (interpret (one (together A) P) V p () z ↔ interpret (one (together A) P) V q () z)

theorem forPeople (em : EM) (a : uses m d) :
    ∃ p, withinDepth m 2 p ∧ onPeople p d := by
  obtain ⟨p,b,h⟩ := normal em m d
  refine ⟨p,b,?_⟩
  intro X I A P f V i x l
  have q := acceptsHere f.2.1 i
  have g := legalChart em q.1 q.2 m (fun n y => V n y i)
  exact (codeTruth em f V p b.1 i x l).trans
    ((h _ _ g).trans (codeTruth em f V d a i x l).symm)

theorem fromRoom (d : Phrase) : depth (translate false d) = depth d := by
  induction d with
  | yes | atom _ | bearer | necessary => rfl
  | oppositeOf _ a => exact a
  | can _ a | existsNow _ a | positive _ a | essence _ a =>
    exact congrArg Nat.succ a
  | both _ _ a b => simp only [translate,depth,a,b]

theorem forPlaces (em : EM) (a : uses m d) :
    ∃ p, withinDepth m 2 p ∧ onPlaces p d := by
  obtain ⟨p,b,h⟩ := forPeople em ((sameWords true d).mpr a)
  refine ⟨translate false p,⟨(sameWords false p).mpr b.1,?_⟩,?_⟩
  · rw [fromRoom]
    exact b.2
  intro X I A P k j V z
  have u := fun n => matchPanel A (V n)
  exact (asPlaces k j u p z).trans ((h (rowsToPeople k j).1
    (fun n => panel A (V n)) (index A z) (value A z) z.property).trans
      (asPeople k j u d z).symm)
end Cell

#print axioms Cell.onPeople
#print axioms Cell.onPlaces
#print axioms Cell.forPeople
#print axioms Cell.fromRoom
#print axioms Cell.forPlaces
