import OnlyEssences

namespace Cell
open Plan Preimage TheoremIV
variable {X : Type} {m : Nat} {r : Table (Sign m)} {U : Family X}

def firstSeats (r : Table (Sign m)) (x : Seat m Empty) :=
  r.present x.1 ∧ x.2 = .inl false

def once (r : Table (Sign m)) :=
  leftSeat Empty r.chosen :: (words m).map (row false)

theorem firstFew (em : EM) (h : Legal r) (x : Seat m Empty) (a : firstSeats r x) :
    x ∈ once r := by
  rcases x with ⟨⟨w,b⟩,d⟩
  have e : d = .inl false := a.2
  subst d
  rcases propPair em b with f | f
  · subst b
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,allWords em m w,rfl⟩)
  · subst b
    have g := (h.only _ a.1 True.intro).1
    exact List.mem_cons.mpr (.inl (congrArg (leftSeat Empty) g))

theorem inRow (em : EM) (h : Legal r) (b : r.chosen.wins)
    (q : Phrase) (a : uses m q) (x : Seat m Empty) (w : admits r x) :
    meaning (admits r) (atPoint (leftSeat Empty r.chosen)) (badge m Empty) q x ↔
    eval r q x.1 := by
  let F : Unit → SubsetOf (Seat m Empty) := fun _ => admits r
  let L : Unit → Family (Seat m Empty) := fun _ => atPoint (leftSeat Empty r.chosen)
  let Z := fun n (y : Seat m Empty) (_ : Unit) => badge m Empty n y
  have l : Suitable F L := fun _ => ⟨principal _,⟨h.chosen,.inl rfl⟩⟩
  exact (toLocal em l Z () q x w).symm.trans
    (wholePhrase em l (V:=Z) (i:=()) (principalSeats Empty h b) q a x w)

theorem representsAll (em : EM) (h : Legal r) (b : r.chosen.wins) :
    represents m (admits r) (firstSeats r) (atPoint (leftSeat Empty r.chosen))
      (badge m Empty) := by
  rintro q a ⟨x,u,v⟩
  exact ⟨leftSeat Empty x.1,⟨u.1,rfl⟩,(inRow em h b q a (leftSeat Empty x.1) ⟨u.1,.inl rfl⟩).mpr
    ((inRow em h b q a x u).mp v)⟩

theorem countBound (em : EM) {q : Phrase} (a : uses m q) (z : pointTest m q) :
    short ((2^m+1)+essCost q) q := by
  obtain ⟨u,s,l,g,p,v⟩ := z
  let D := Seat m Empty
  let U := atPoint (leftSeat Empty u.chosen)
  have j : within (firstSeats u) (admits u) := fun _ k => ⟨k.1,.inl k.2⟩
  have b : U (firstSeats u) := ⟨l.chosen,rfl⟩
  obtain ⟨C,⟨c,_⟩,⟨xs,k,w⟩,r,t⟩ := afterRepresentatives em (principal _) b j
      (representsAll em l g) q a
  let x := leftSeat Empty s
  have d : C x := c x ⟨p,rfl⟩
  let F : Unit → SubsetOf D := fun _ => C
  let L : Unit → Family D := fun _ => U
  let Z := fun n (y : D) (_ : Unit) => badge m Empty n y
  have y : Suitable F L := fun _ => ⟨principal _,r⟩
  have saved := (t x d).mp ((inRow em l g q a x ⟨p,.inl rfl⟩).mpr v)
  refine ⟨D,Unit,F,_,Z,(),x,once u ++ xs,fun _ => ⟨x,d⟩,makeHere y,d,
    (toLocal em y Z () q x d).mpr saved,?_,?_⟩
  · intro e f
    exact (partOf _ _).mpr ((w e f).imp (firstFew em l e) id)
  · rw [List.length_append,once,List.length_cons,List.length_map,wordsLength]
    exact Nat.add_le_add (Nat.le_refl _) k

end Cell

#print axioms Cell.firstSeats
#print axioms Cell.once
#print axioms Cell.firstFew
#print axioms Cell.inRow
#print axioms Cell.representsAll
#print axioms Cell.countBound
