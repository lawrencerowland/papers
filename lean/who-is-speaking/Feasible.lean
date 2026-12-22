import Slots

/- A test for satisfiability, uniform in the availability of a free
   ultrafilter. Existing finite populations and distinct infinite
   populations need not have the same theory. -/
namespace Cell
open Plan TheoremIV Preimage

def somewhere := ∃ (D : Type) (F : Family D), FreeOn F

variable {X : Type} {m : Nat} {r : Table (Sign m)}
def possible (r : Table (Sign m)) := Legal r ∧ (r.chosen.wins ∨ somewhere)
def realizes (r : Table (Sign m)) :=
  ∃ (X : Type) (A : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X)
    (label : X → Sign m), Ultra U ∧ U A ∧ Covers m A U V label r

theorem chartPossible (em : EM) {U : Family X} {A : SubsetOf X}
    (u : Ultra U) (a : U A) (m : Nat) (V : Nat → SubsetOf X) :
    possible (chart m A U V) := by
  refine ⟨legalChart em u a m V,?_⟩
  rcases em (picked m U V).wins with b | b
  · exact .inl b
  · exact .inr ⟨X,U,freePicked u b⟩

theorem build (em : EM) (h : possible r) : realizes r := by
  rcases em r.chosen.wins with b | b
  · exact ⟨Seat m Empty,admits r,atPoint (leftSeat Empty r.chosen),_,_,principal _,⟨h.1.chosen,.inl rfl⟩,principalSeats Empty h.1 b⟩
  · obtain ⟨D,F,f⟩ := h.2.elim (fun t => (b t).elim) id
    have c := manySeats f h.1 b
    have v := (extraFree f r).1
    exact ⟨Seat m D,_,_,_,_,v,v.up c.chooses (fun _ => And.left),c⟩

theorem noPhantom (em : EM) (h : Legal r) (a : realizes r) : possible r := by
  obtain ⟨Y,A,U,V,label,u,_,c⟩ := a
  refine ⟨h,?_⟩
  rcases em r.chosen.wins with b | b
  · exact .inl b
  · refine .inr ⟨Y,U,u,?_⟩
    intro x w
    obtain ⟨_,rfl,t,e⟩ := u.some em (u.meet w c.chooses)
    have a := (c.flag _ t).mp w
    rw [h.winOK,e] at a
    exact b a

def canSay (q : Phrase) :=
  ∃ (D I : Type) (A : I → SubsetOf D) (P : Rule D I)
    (V : Nat → Property D I) (i : I) (x : D),
    (∀ j, ∃ y, A j y) ∧ Full A P ∧ A i x ∧ interpret (here A P) V q x i

def onTable (m : Nat) (d : Phrase) :=
  ∃ (t : Table (Sign m)) (s : Sign m), possible t ∧ t.present s ∧ eval t d s

theorem exactTest (em : EM) (d : Phrase) (b : uses m d) :
    canSay d ↔ onTable m d := by
  constructor
  · rintro ⟨D,I,A,P,V,i,x,_,h,e,v⟩
    have u := acceptsHere h.2.1 i
    exact ⟨_,_,chartPossible em u.1 u.2 m (fun n y => V n y i),⟨x,e,rfl⟩,
      (codeTruth em h V d b i x e).mp v⟩
  · rintro ⟨t,s,h,e,v⟩
    obtain ⟨D,A,U,V,label,u,a,c⟩ := build em h
    obtain ⟨x,w,rfl⟩ := (c.seen s).mp e
    let L : Unit → Family D := fun _ => U
    let Z : Nat → Property D Unit := fun n y _ => V n y
    have l : Suitable (fun _ => A) L := fun _ => ⟨u,a⟩
    exact ⟨D,Unit,_,_,Z,(),x,fun _ => ⟨x,w⟩,makeHere l,w,
      (wholePhrase em l (V:=Z) (i:=()) c d b x w).mpr v⟩

def inPlaces (q : Phrase) :=
  ∃ (D I : Type) (A : I → SubsetOf D) (P : Policy (Signed A))
    (Y : Nat → Property Unit (Signed A)) (s : Signed A),
    (∀ j, ∃ y, A j y) ∧ five (together A) P ∧ interpret (one (together A) P) Y q () s

theorem satShift (d : Phrase) : inPlaces d ↔ canSay (translate true d) := by
  constructor
  · rintro ⟨D,I,A,P,Y,s,u,p,v⟩
    exact ⟨D,I,A,_,_,index A s,value A s,u,(rowsToPeople u p).1,s.property,
       (asPeople u p (fun n => matchPanel A (Y n)) d s).mp v⟩
  · rintro ⟨D,I,A,Q,Z,i,x,u,h,a,v⟩
    let s : Signed A := ⟨(i,x),a⟩
    have p := peopleToRows u h
    have t := asPeople u p.1 (fun n => matchStrip A (Z n)) d s
    rw [p.2] at t
    exact ⟨D,I,A,_,_,s,u,p.1,t.mpr v⟩

theorem testPlaces (em : EM) (d : Phrase) (b : uses m d) :
    inPlaces d ↔ onTable m (translate true d) :=
  (satShift d).trans (exactTest em _ ((sameWords true d).mpr b))

def budget : Phrase → Nat
  | .atom n => n + 1
  | .oppositeOf u | .can u | .existsNow u | .positive u | .essence u => budget u
  | .both u v => max (budget u) (budget v)
  | .yes | .bearer | .necessary => 0

theorem enough (d : Phrase) {n : Nat} (le : budget d ≤ n) : uses n d := by
  induction d generalizing n with
  | atom _ => exact le
  | yes | necessary | bearer => exact True.intro
  | oppositeOf _ h | can _ h | existsNow _ h | positive _ h | essence _ h => exact h le
  | both _ _ h k =>
    exact ⟨h (Nat.le_trans (Nat.le_max_left _ _) le), k (Nat.le_trans (Nat.le_max_right _ _) le)⟩

theorem bounded (em : EM) (d : Phrase) :
    (canSay d ↔ onTable (budget d) d) ∧
    (inPlaces d ↔ onTable (budget d) (translate true d)) :=
  ⟨exactTest em d (enough d (Nat.le_refl _)),testPlaces em d (enough d (Nat.le_refl _))⟩

end Cell

#print axioms Cell.somewhere
#print axioms Cell.possible
#print axioms Cell.realizes
#print axioms Cell.chartPossible
#print axioms Cell.build
#print axioms Cell.noPhantom
#print axioms Cell.canSay
#print axioms Cell.onTable
#print axioms Cell.exactTest
#print axioms Cell.inPlaces
#print axioms Cell.satShift
#print axioms Cell.testPlaces
#print axioms Cell.budget
#print axioms Cell.enough
#print axioms Cell.bounded
