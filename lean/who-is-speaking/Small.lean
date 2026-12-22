import ExactRecord

namespace Cell
open Plan Preimage TheoremIV

variable {X : Type} {m : Nat} {r : Table (Sign m)} {U : Family X}

theorem finiteDecides (em : EM) (u : Ultra U) (l : List X)
    (h : U (fun x => x ∈ l)) : ∃ a, U (fun x => x = a) := by
  induction l with
  | nil =>
    apply False.elim
    exact u.empty (u.up h (fun _ e => by cases e))
  | cons x xs ih =>
    rcases em (U (fun y => y = x)) with p | p
    · exact ⟨x,p⟩
    · exact ih (u.up (u.meet h ((u.neg _).mpr p))
         (fun _ a => (List.mem_cons.mp a.1).elim (fun z => (a.2 z).elim) id))

theorem finitePicked (em : EM) (u : Ultra U) (l : List X)
    (h : U (fun x => x ∈ l)) (m : Nat) (V : Nat → SubsetOf X) : (picked m U V).wins := by
  obtain ⟨x,a⟩ := finiteDecides em u l h
  exact u.up a (fun y e => (show U (fun z => z = y) from e.symm ▸ a))

def row (b : Bool) {m : Nat} (w : Fin m → Prop) : Seat m Empty :=
  (⟨w,False⟩,.inl b)
def roster (r : Table (Sign m)) :=
  leftSeat Empty r.chosen :: ((words m).map (row false) ++ (words m).map (row true))

theorem slotsBound (r : Table (Sign m)) :
    (roster r).length = 2^(m+1)+1 := by
  rw [roster,List.length_cons,List.length_append,List.length_map,List.length_map,
    wordsLength,Nat.pow_succ,Nat.mul_two]

theorem seatsListed (em : EM) (h : Legal r)
    (x : Seat m Empty) (a : admits r x) : x ∈ roster r := by
  rcases em x.1.wins with b | b
  · have k := h.only x.1 a.1 b
    exact List.mem_cons.mpr (.inl ((soleSeat x a k.2).trans (congrArg (leftSeat Empty) k.1)))
  · rcases x with ⟨⟨w,f⟩,s⟩
    have e : f = False := propext ⟨b,False.elim⟩
    subst f
    refine List.mem_cons.mpr (.inr ((partOf _ _).mpr ?_))
    cases s with
    | inr i => cases i
    | inl v =>
      cases v with
      | false => exact .inl (List.mem_map.mpr ⟨w,allWords em m w,rfl⟩)
      | true => exact .inr (List.mem_map.mpr ⟨w,allWords em m w,rfl⟩)

def short (N : Nat) (q : Phrase) :=
  ∃ (D I : Type) (A : I → SubsetOf D) (P : Rule D I)
    (V : Nat → Property D I) (i : I) (x : D) (l : List D),
    (∀ j, ∃ y, A j y) ∧ Full A P ∧ A i x ∧ interpret (here A P) V q x i ∧
    (∀ y, A i y → y ∈ l) ∧ l.length ≤ N

def pointTest (m : Nat) (d : Phrase) :=
  ∃ (r : Table (Sign m)) (s : Sign m), Legal r ∧ r.chosen.wins ∧ r.present s ∧ eval r d s

theorem pointOfSmall (em : EM) {N : Nat} {d : Phrase} (b : uses m d)
    (z : short N d) : pointTest m d := by
  obtain ⟨D,I,A,P,V,i,x,l,_,f,a,g,cover,_⟩ := z
  obtain ⟨u,h⟩ := acceptsHere f.2.1 i
  let v := fun n y => V n y i
  exact ⟨_,_,legalChart em u h m v,finitePicked em u l (u.up h cover) m v,
     ⟨x,a,rfl⟩,(codeTruth em f V d b i x a).mp g⟩

theorem smallOfPoint (em : EM) {d : Phrase} (b : uses m d) (z : pointTest m d) :
    short (2^(m+1)+1) d := by
  obtain ⟨u,s,l,g,p,v⟩ := z
  let D := Seat m Empty
  let A : Unit → SubsetOf D := fun _ => admits u
  let L : Unit → Family D := fun _ => atPoint (leftSeat Empty u.chosen)
  let Z : Nat → Property D Unit := fun n y _ => badge m Empty n y
  have c := principalSeats Empty l g
  have h : Suitable A L := fun _ => ⟨principal _,⟨l.chosen,.inl rfl⟩⟩
  obtain ⟨x,a,rfl⟩ := (c.seen s).mp p
  exact ⟨D,Unit,A,_,Z,(),x,roster u,fun _ => ⟨x,a⟩,makeHere h,a,
    (wholePhrase em h (V:=Z) (i:=()) c d b x a).mpr v,seatsListed em l,Nat.le_of_eq (slotsBound u)⟩

theorem smallTest (em : EM) {d : Phrase} (b : uses m d) :
    (∃ N, short N d) ↔ pointTest m d :=
  ⟨fun ⟨_,z⟩ => pointOfSmall em b z,fun z => ⟨_,smallOfPoint em b z⟩⟩

end Cell

#print axioms Cell.finiteDecides
#print axioms Cell.finitePicked
#print axioms Cell.row
#print axioms Cell.roster
#print axioms Cell.slotsBound
#print axioms Cell.seatsListed
#print axioms Cell.short
#print axioms Cell.pointTest
#print axioms Cell.pointOfSmall
#print axioms Cell.smallOfPoint
#print axioms Cell.smallTest
