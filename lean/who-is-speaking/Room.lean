import Collect

/- A room can discard whole types and choose which remaining types have
   a second seat. A legal room has a unique bearer. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

def room (r : Table (Sign m)) (A B : Sign m → Prop) : Table (Sign m) :=
  ⟨r.tick,r.winner,fun t => r.present t ∧ A t,
   fun t => (r.present t ∧ A t) ∧ t ≠ r.chosen ∧ B t,r.chosen⟩

theorem roomOK (l : Legal r) (g : r.chosen.wins) {A B : Sign m → Prop} (a : A r.chosen) :
    Legal (room r A B) :=
  ⟨l.lightOK,l.winOK,⟨l.chosen,a⟩,fun _ b => b.1,
    fun _ b w => ⟨(l.only _ b.1 w).1,fun y => y.2.1 (l.only _ b.1 w).1⟩,
    fun j => (j g).elim⟩

def spare (t : Sign m) : Seat m Empty := (t,.inl true)

theorem seatBound (em : EM) (l : Legal r) (g : r.chosen.wins) (b : r.present s)
    (a : uses m q) (v : eval r q s) (xs ys : List (Seat m Empty))
    (left : ∀ t, r.present t → leftSeat Empty t ∈ xs)
    (right : ∀ t, r.more t → spare t ∈ ys) :
    short (xs.length + ys.length) q := by
  refine actualList (A:=admits r) (x:=leftSeat Empty s) em (principal (leftSeat Empty r.chosen)) ⟨l.chosen,.inl rfl⟩
    ⟨b,.inl rfl⟩ ((inRow em l g q a (leftSeat Empty s) ⟨b,.inl rfl⟩).mpr v)
    (xs++ys) ?_ (by rw [List.length_append];exact Nat.le_refl _)
  rintro ⟨t,j⟩ p
  apply (partOf _ _).mpr
  cases j with
  | inr j => cases j
  | inl j =>
    cases j with
    | false => exact .inl (left t p.1)
    | true =>
      rcases p.2 with e | e
      · cases e
      · exact .inr (right _ e.1)

theorem oncePlus (em : EM) (l : Legal r) (g : r.chosen.wins) (b : r.present s)
    (a : uses m q) (v : eval r q s) (L : List (Sign m))
    (right : ∀ t, r.more t → t ∈ L) : short (2^m + 1 + L.length) q := by
  have p := seatBound em l g b a v (once r) (L.map spare)
    (fun t w => firstFew em l (leftSeat Empty t) ⟨w,rfl⟩)
    (fun t w => List.mem_map.mpr ⟨t,right _ w,rfl⟩)
  rw [once,List.length_cons,List.length_map,wordsLength,List.length_map] at p
  exact p

theorem zeroUpper (em : EM) (a : withinDepth m 0 q) (z : pointTest m q) : short 2 q := by
  obtain ⟨r,s,l,g,b,v⟩ := z
  let A := fun t => t = r.chosen ∨ t = s
  let u := room r A (fun _ => False)
  have k : Legal u := roomOK l g (Or.inl rfl)
  have p : u.present s := ⟨b,Or.inr rfl⟩
  have f := (flatMatch l k s q a).mp v
  refine seatBound em k g p a.1 f [leftSeat Empty r.chosen,leftSeat Empty s] [] ?_
    (fun _ w => w.2.2.elim)
  intro t j
  rcases j.2 with e|e
  · exact List.mem_cons.mpr (.inl (congrArg _ e))
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (congrArg _ e)))

theorem onceUpper (em : EM) (l : Legal r) (g : r.chosen.wins)
    (b : r.present s) (a : withinDepth m 1 q) (v : eval r q s) (w : ¬r.more s) :
    short (2^m + 1) q := by
  let u := room r (fun _ => True) (fun _ => False)
  have k : Legal u := roomOK l g True.intro
  have j : near r u s s := ⟨rfl,rfl,fun _ => ⟨fun p => ⟨p,True.intro⟩,And.left⟩,
    ⟨fun h => (w h).elim,fun h => h.2.2.elim⟩⟩
  exact oncePlus em k g ⟨b,True.intro⟩ a.1 ((nearMatch l k j q a).mp v)
    [] (fun _ h => h.2.2.elim)

end Cell

#print axioms Cell.room
#print axioms Cell.roomOK
#print axioms Cell.spare
#print axioms Cell.seatBound
#print axioms Cell.oncePlus
#print axioms Cell.zeroUpper
#print axioms Cell.onceUpper
