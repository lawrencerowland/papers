import StrictDepth

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

open TheoremIV

/- The cluster has at least two worlds in both examples. At every
   occupied cell NE therefore translates to a false statement. -/
def awayFromOne : Phrase → Phrase
  | .yes => .yes
  | .atom n => .atom n
  | .oppositeOf u => .oppositeOf (awayFromOne u)
  | .both u v => .both (awayFromOne u) (awayFromOne v)
  | .can u => .existsNow (awayFromOne u)
  | .existsNow u => .can (awayFromOne u)
  | .positive u => .positive (awayFromOne u)
  | .essence u => .essence (awayFromOne u)
  | .bearer => .bearer
  | .necessary => .oppositeOf .yes

theorem awayFromOneDepth (q : Phrase) : depth (awayFromOne q) = depth q := by
  induction q with
  | yes | atom _ | bearer | necessary => rfl
  | oppositeOf _ a => exact a
  | can _ a | existsNow _ a | positive _ a | essence _ a => exact congrArg Nat.succ a
  | both _ _ a b => simp only [awayFromOne,depth,a,b]

theorem awayFromOneMarks (q : Phrase) : uses m (awayFromOne q) ↔ uses m q := by
  induction q with
  | atom _ | yes | bearer | necessary => exact Iff.rfl
  | oppositeOf _ a | can _ a | existsNow _ a | positive _ a | essence _ a => exact a
  | both _ _ a b => exact and_congr a b

theorem asCrowded (q : Phrase) (b : Prop) (s : Sign m) :
    eval (crowd m b) (translate true q) s ↔ eval (crowd m b) (awayFromOne q) s := by
  induction q generalizing s with
  | yes | atom _ | bearer => exact Iff.rfl
  | necessary =>
    constructor
    · intro h _
      have z := h.2.2
      exact different ((z (unmarked m True) (.inl rfl) True.intro).trans
        (z (unmarked m False) (.inr rfl) True.intro).symm)
    · intro h
      exact (h True.intro).elim
  | oppositeOf _ a => exact not_congr (a _)
  | both _ _ a c => exact and_congr (a _) (c _)
  | existsNow _ a | positive _ a => exact a _
  | can _ a =>
    constructor
    · rintro ⟨x,l,w⟩
      exact ⟨x,l,(a _).mp w⟩
    · rintro ⟨x,l,w⟩
      exact ⟨x,l,(a _).mpr w⟩
  | essence _ a =>
    constructor
    · rintro ⟨x,l,w⟩
      exact ⟨(a _).mp x,l,fun y e f => w y e ((a _).mpr f)⟩
    · rintro ⟨x,l,w⟩
      exact ⟨(a _).mpr x,l,fun y e f => w y e ((a _).mp f)⟩

theorem placeToPoint (em : EM) (c : possible r) (a : r.present s) {p q : Phrase}
    (w : uses m p) (z : uses m q) (h : onPlaces p q) :
    eval r (translate true p) s ↔ eval r (translate true q) s := by
  obtain ⟨D,A,U,V,label,u,b,g⟩ := build em c
  obtain ⟨x,f,rfl⟩ := (g.seen s).mp a
  let L : Unit → Family D := fun _ => U
  let Z : Nat → Property D Unit := fun n y _ => V n y
  let B : Unit → SubsetOf D := fun _ => A
  have l : Suitable B L := fun _ => ⟨u,b⟩
  have k : ∀ i, ∃ y, B i y := fun _ => ⟨x,f⟩
  let y : Signed B := ⟨((),x),f⟩
  have v := peopleToRows k (makeHere l)
  have j := h k v.1 (fun n => strip B (Z n)) y
  have back := fun n => matchStrip B (Z n)
  have t := (asPeople k v.1 back p y).symm.trans (j.trans (asPeople k v.1 back q y))
  rw [v.2] at t
  exact (wholePhrase em l (V:=Z) (i:=()) g _ ((sameWords true p).mpr w) x f).symm.trans
    (t.trans (wholePhrase em l (V:=Z) (i:=()) g _ ((sameWords true q).mpr z) x f))

theorem noShorterPlaces (em : EM) (m : Nat) :
    ¬ ∃ p, withinDepth m 1 p ∧ onPlaces p (translate false pairOfOthers) := by
  rintro ⟨p,z,h⟩
  have g := fun b => placeToPoint em (validCrowd m b) (s:=unmarked m True) (.inl rfl)
    z.1 ((sameWords false pairOfOthers).mpr (withinPair m).1) h
  have y : withinDepth m 1 (awayFromOne p) :=
    ⟨(awayFromOneMarks p).mpr z.1,(awayFromOneDepth p).symm ▸ z.2⟩
  have j : ∀ b, eval (crowd m b) (awayFromOne p) (unmarked m True) ↔ b :=
    fun b => (asCrowded p b _).symm.trans ((g b).trans (twoTell em m b))
  exact (j False).mp ((oneSame m _ y).mp ((j True).mpr True.intro))

end Cell

#print axioms Cell.awayFromOne
#print axioms Cell.awayFromOneDepth
#print axioms Cell.awayFromOneMarks
#print axioms Cell.asCrowded
#print axioms Cell.placeToPoint
#print axioms Cell.noShorterPlaces
