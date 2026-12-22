import Linear

/- When the starting population already has a representative of each
   occupied signature, all the ordinary existential requests are safe. -/
namespace Cell
open Preimage Plan TheoremIV
variable {X : Type} {m : Nat} {A B C : SubsetOf X} {U : Family X} {V : Nat → SubsetOf X}

def essCost : Phrase → Nat
  | .yes | .atom _ | .bearer | .necessary => 0
  | .both d e => essCost d + essCost e
  | .essence d => essCost d + 1
  | .oppositeOf d | .positive d | .existsNow d | .can d => essCost d

def essList (A : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X) :
    Phrase → List (Family X)
  | .yes | .atom _ | .bearer | .necessary => []
  | .both d e => essList A U V d ++ essList A U V e
  | .essence d => keepOther A (meaning A U V d) :: essList A U V d
  | .oppositeOf d | .positive d | .existsNow d | .can d => essList A U V d

theorem countEss (q : Phrase) : (essList A U V q).length = essCost q := by
  induction q with
  | yes | atom _ | bearer | necessary => rfl
  | oppositeOf _ h | can _ h | positive _ h | existsNow _ h => exact h
  | essence _ h => rw [essList,List.length_cons,h,essCost]
  | both _ _ h k => rw [essList,List.length_append,h,k,essCost]

theorem smaller (q : Phrase) : ∀ R, R ∈ essList A U V q → R ∈ needed A U V q := by
  induction q with
  | yes | atom _ | bearer | necessary => exact fun _ => id
  | oppositeOf _ h | can _ h | positive _ h => exact h
  | existsNow _ h => exact fun _ t => List.mem_cons_of_mem _ (h _ t)
  | essence _ h =>
    intro R u
    rcases List.mem_cons.mp u with rfl | v
    · exact List.Mem.head _
    · exact List.mem_cons_of_mem _ (h _ v)
  | both _ _ h k =>
    intro R u
    apply (partOf _ _).mpr
    exact ((partOf _ _).mp u).imp (h _) (k _)

def represents (m : Nat) (A B : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X) :=
  ∀ d, uses m d → keepOne A (meaning A U V d) B

theorem allNeeded (z : represents m A B U V) (i : within B C) (q : Phrase) (b : uses m q) :
    doneAll (essList A U V q) C → doneAll (needed A U V q) C := by
  induction q with
  | yes | atom _ | bearer | necessary => exact id
  | oppositeOf _ h | can _ h | positive _ h => exact h b
  | existsNow d h =>
    intro a t v
    rcases List.mem_cons.mp v with rfl | k
    · intro u
      obtain ⟨x,e,w⟩ := z d b u
      exact ⟨x,i _ e,w⟩
    · exact h b a t k
  | essence _ h =>
    intro a t v
    rcases List.mem_cons.mp v with rfl | k
    · exact a _ (List.Mem.head _)
    · exact h b (fun _ y => a _ (List.mem_cons_of_mem _ y)) t k
  | both _ _ h k =>
    intro a t v
    rcases (partOf _ _).mp v with f | f
    · exact h b.1 (fun _ y => a _ ((partOf _ _).mpr (.inl y))) t f
    · exact k b.2 (fun _ y => a _ ((partOf _ _).mpr (.inr y))) t f

theorem afterRepresentatives (em : EM) (u : Ultra U) (b : U B) (s : within B A)
    (z : represents m A B U V) (q : Phrase) (a : uses m q) :
    ∃ C, between A B C ∧ added (essCost q) B C ∧ U C ∧
       ∀ x, C x → (meaning A U V q x ↔ meaning C U V q x) := by
  have ok := permitted (A:=A) em U V q
  obtain ⟨C,d,h,g⟩ := postpone em (essList A U V q) s (fun R t => ok R (smaller q R t))
  rw [countEss] at h
  have c := u.up b d.1
  exact ⟨C,d,h,c,shrink u c d.2 q (allNeeded z d.1 q a g)⟩

end Cell

#print axioms Cell.essCost
#print axioms Cell.essList
#print axioms Cell.countEss
#print axioms Cell.smaller
#print axioms Cell.represents
#print axioms Cell.allNeeded
#print axioms Cell.afterRepresentatives
