import FiniteSigns

namespace Cell
open Preimage

variable {X : Type} {m : Nat} {A : SubsetOf X} {U : Family X}
  {V : Nat → SubsetOf X} {r : Table (Sign m)}

structure Legal (r : Table (Sign m)) : Prop where
  lightOK : r.tick = light
  winOK : r.winner = Sign.wins
  chosen : r.present r.chosen
  two : ∀ t, r.more t → r.present t
  only : ∀ t, r.present t → t.wins → t = r.chosen ∧ ¬r.more t
  plural : ¬r.chosen.wins → r.more r.chosen

theorem onlyOne (em : EM) (u : Ultra U) {x y : X}
    (p : U (fun z => z = x)) (q : U (fun z => z = y)) : x = y := by
  obtain ⟨_,a,b⟩ := u.some em (u.meet p q)
  exact a.symm.trans b

theorem uniqueWin (em : EM) (u : Ultra U) (m : Nat) (V : Nat → SubsetOf X)
    {x : X} (h : U (fun y => y = x)) :
    code m U V x = picked m U V := by
  obtain ⟨_,rfl,k⟩ := u.some em (u.meet h (picksCode em u m V))
  exact k

theorem freePicked (u : Ultra U) {V : Nat → SubsetOf X}
    (h : ¬(picked m U V).wins) : FreeOn U :=
  ⟨u,fun _ b => h (u.up b (fun y t =>
    (show U (fun z => z = y) from t.symm ▸ b)))⟩

theorem freeTwo (em : EM) (u : FreeOn U) (p : SubsetOf X) (a : U p) :
    ∃ x y, p x ∧ p y ∧ x ≠ y := by
  obtain ⟨x,h⟩ := u.1.some em a
  obtain ⟨y,k,r⟩ := u.1.some em (u.1.meet a ((u.1.neg _).mpr (u.2 x)))
  exact ⟨x,y,h,k,fun e => r e.symm⟩

theorem legalChart (em : EM) (u : Ultra U) (a : U A) (m : Nat)
    (V : Nat → SubsetOf X) : Legal (chart m A U V) := by
  refine ⟨rfl,rfl,occupied em u a m V,?_,?_,?_⟩
  · rintro t ⟨x,_,w,_,e,_,_⟩
    exact ⟨x,w,e⟩
  · rintro t ⟨x,_,rfl⟩ w
    refine ⟨uniqueWin em u m V w,?_⟩
    rintro ⟨y,z,_,_,k,l,n⟩
    have b : (code m U V y).wins := k.symm ▸ w
    have c : (code m U V z).wins := l.symm ▸ w
    exact n (onlyOne em u b c)
  · intro h
    obtain ⟨x,y,⟨b,s⟩,⟨c,t⟩,n⟩ :=
      freeTwo em (freePicked u h) _ (u.meet a (picksCode em u m V))
    exact ⟨x,y,b,c,s,t,n⟩

theorem placeType (h : Legal r) (t : Sign m) (a : r.present t) :
    (t.wins ↔ t = r.chosen ∧ r.chosen.wins) := by
  constructor
  · intro b
    have k := (h.only t a b).1
    exact ⟨k,k ▸ b⟩
  · rintro ⟨e,z⟩
    exact e.symm ▸ z

end Cell

#print axioms Cell.Legal
#print axioms Cell.onlyOne
#print axioms Cell.uniqueWin
#print axioms Cell.freePicked
#print axioms Cell.freeTwo
#print axioms Cell.legalChart
#print axioms Cell.placeType
