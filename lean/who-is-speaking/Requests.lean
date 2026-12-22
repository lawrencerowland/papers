import Repair

namespace Cell
open Plan TheoremIV Preimage
variable {X : Type} {A B : SubsetOf X}

def nonempty (A p : SubsetOf X) := ∃ x, A x ∧ p x
def keepOne (A p : SubsetOf X) : Family X := fun B => nonempty A p → nonempty B p
def keepOther (A p : SubsetOf X) : Family X := fun B =>
  ∀ x, B x → p x → (∀ y, B y → p y → y=x) → ∀ y, A y → p y → y=x

theorem repairOne (em : EM) (A p : SubsetOf X) : fixable A (keepOne A p) := by
  intro B _ f
  obtain ⟨⟨x,t,z⟩,_⟩ := em.fails f
  exact ⟨x,t,fun _ _ a _ => ⟨x,a,z⟩⟩

theorem repairOther (em : EM) (A p : SubsetOf X) : fixable A (keepOther A p) := by
  intro B _ f
  obtain ⟨x,u⟩ := em.missing f
  obtain ⟨a,v⟩ := em.fails u
  obtain ⟨b,s⟩ := em.fails v
  obtain ⟨_,g⟩ := em.fails s
  obtain ⟨y,o⟩ := em.missing g
  obtain ⟨j,m⟩ := em.fails o
  obtain ⟨k,n⟩ := em.fails m
  refine ⟨y,j,?_⟩
  intro C w l z _ _ one
  exact (n ((one _ l k).trans (one _ (w _ a) b).symm)).elim

def meaning (A : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X) :
    Phrase → SubsetOf X
  | .yes => fun _ => True
  | .atom n => V n
  | .oppositeOf q => fun x => ¬meaning A U V q x
  | .both q h => fun x => meaning A U V q x ∧ meaning A U V h x
  | .can q => meaning A U V q
  | .existsNow q => fun _ => nonempty A (meaning A U V q)
  | .positive q => fun _ => U (meaning A U V q)
  | .essence q => fun x => meaning A U V q x ∧ ∀ y, A y → meaning A U V q y → y=x
  | .bearer => fun x => U (fun y => y=x)
  | .necessary => fun _ => True

def needed (A : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X) :
    Phrase → List (Family X)
  | .yes | .bearer | .atom _ | .necessary => []
  | .both q h => needed A U V q ++ needed A U V h
  | .existsNow q => keepOne A (meaning A U V q) :: needed A U V q
  | .essence q => keepOther A (meaning A U V q) :: needed A U V q
  | .oppositeOf q | .can q | .positive q => needed A U V q

def cost : Phrase → Nat
  | .yes | .bearer | .atom _ | .necessary => 0
  | .both q h => cost q + cost h
  | .existsNow q | .essence q => cost q + 1
  | .oppositeOf q | .can q | .positive q => cost q

theorem bill (U : Family X) (V : Nat → SubsetOf X) (q : Phrase) :
    (needed A U V q).length = cost q := by
  induction q with
  | yes | atom _ | bearer | necessary => rfl
  | oppositeOf _ h | can _ h | positive _ h => exact h
  | existsNow _ h | essence _ h => rw [needed,List.length_cons,h,cost]
  | both _ _ h g => rw [needed,List.length_append,h,g,cost]

theorem permitted (em : EM) (U : Family X) (V : Nat → SubsetOf X)
    (q : Phrase) : ∀ R, R ∈ needed A U V q → fixable A R := by
  induction q with
  | yes | atom _ | bearer | necessary => intro _ h; cases h
  | oppositeOf _ h | can _ h | positive _ h => exact h
  | existsNow _ h =>
    intro R v
    rcases List.mem_cons.mp v with rfl | k
    · exact repairOne em _ _
    · exact h _ k
  | essence _ h =>
    intro R v
    rcases List.mem_cons.mp v with rfl | k
    · exact repairOther em _ _
    · exact h _ k
  | both _ _ h k =>
    intro _ v
    exact ((partOf _ _).mp v).elim (h _) (k _)

end Cell

#print axioms Cell.nonempty
#print axioms Cell.keepOne
#print axioms Cell.keepOther
#print axioms Cell.repairOne
#print axioms Cell.repairOther
#print axioms Cell.meaning
#print axioms Cell.needed
#print axioms Cell.cost
#print axioms Cell.bill
#print axioms Cell.permitted
