import Reduce

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

open TheoremIV

def unmarked (m : Nat) (p : Prop) : Sign m := ⟨fun _ => False,p⟩

theorem different : unmarked m True ≠ unmarked m False := by
  intro h
  have d : True = False := congrArg Sign.wins h
  exact d ▸ True.intro

def crowd (m : Nat) (b : Prop) : Table (Sign m) :=
  ⟨light,Sign.wins,fun x => x = unmarked m True ∨ x = unmarked m False,
    fun x => x = unmarked m False ∧ b,unmarked m True⟩

theorem validCrowd (m : Nat) (b : Prop) : possible (crowd m b) := by
  refine ⟨⟨rfl,rfl,.inl rfl,fun _ a => .inr a.1,?_,?_⟩,.inl True.intro⟩
  · rintro x (rfl|rfl) h
    · exact ⟨rfl,fun j => different j.1⟩
    · exact False.elim h
  · exact fun f => (f True.intro).elim

theorem oneSame (m : Nat) :
    atMost 1 (crowd m True) (crowd m False) (unmarked m True) (unmarked m True) := by
  apply nearMatch (validCrowd _ _).1 (validCrowd _ _).1
  exact ⟨rfl,rfl,fun _ => Iff.rfl,⟨fun z => (different z.1).elim,
    fun z => (different z.1).elim⟩⟩

def pairOfOthers := again (.oppositeOf .bearer)

theorem withinPair (m : Nat) : withinDepth m 2 pairOfOthers :=
  ⟨⟨True.intro,True.intro⟩,Nat.le_refl _⟩

theorem twoTell (em : EM) (m : Nat) (b : Prop) :
    eval (crowd m b) pairOfOthers (unmarked m True) ↔ b := by
  constructor
  · rintro ⟨x,xp,xn,f⟩
    rcases xp with rfl | rfl
    · exact (xn True.intro).elim
    · have v : ∀ y, (crowd m b).present y →
          eval (crowd m b) (.oppositeOf .bearer) y → y = unmarked m False := by
        rintro y (rfl|rfl) h
        · exact (h True.intro).elim
        · rfl
      have a : ¬¬b := fun z => f ⟨xn,fun c => z c.2,v⟩
      exact em.dne a
  · intro h
    exact ⟨unmarked m False,.inr rfl,fun t => t,fun z => z.2.1 ⟨rfl,h⟩⟩

theorem atSign (em : EM) (c : possible r) (a : r.present s) {p q : Phrase}
    (w : uses m p) (z : uses m q) (h : onPeople p q) : eval r p s ↔ eval r q s := by
  obtain ⟨D,A,U,V,label,u,b,g⟩ := build em c
  obtain ⟨x,f,rfl⟩ := (g.seen s).mp a
  let L : Unit → Family D := fun _ => U
  let Z : Nat → Property D Unit := fun n y _ => V n y
  have l : Suitable (fun _ => A) L := fun _ => ⟨u,b⟩
  exact (wholePhrase em l (V:=Z) (i:=()) g p w x f).symm.trans
    ((h (makeHere l) Z () x f).trans (wholePhrase em l (V:=Z) (i:=()) g q z x f))

theorem noShorter (em : EM) (m : Nat) : ¬ ∃ p, withinDepth m 1 p ∧ onPeople p pairOfOthers := by
  rintro ⟨p,z,h⟩
  have g := fun b => atSign em (validCrowd m b) (s:=unmarked m True) (.inl rfl)
    z.1 (withinPair m).1 h
  exact (twoTell em m False).mp ((g False).mp ((oneSame m p z).mp
    ((g True).mpr ((twoTell em m True).mpr True.intro))))

end Cell

#print axioms Cell.unmarked
#print axioms Cell.different
#print axioms Cell.crowd
#print axioms Cell.validCrowd
#print axioms Cell.oneSame
#print axioms Cell.pairOfOthers
#print axioms Cell.withinPair
#print axioms Cell.twoTell
#print axioms Cell.atSign
#print axioms Cell.noShorter
