import Small

/- One formula completely detects the set-theoretic parameter.
   It is never satisfied on a finite population. -/
namespace Cell
open Plan Preimage TheoremIV

def nobody := Phrase.oppositeOf (.existsNow .bearer)

theorem noShort (em : EM) (N : Nat) : ¬ short N nobody := by
  intro a
  obtain ⟨r,s,h,g,_,w⟩ := pointOfSmall em (m:=0) (d:=nobody) True.intro a
  have z : r.winner r.chosen := h.winOK.symm ▸ g
  exact w ⟨r.chosen,h.chosen,z⟩

theorem exactNeed (em : EM) : canSay nobody ↔ somewhere := by
  constructor
  · intro a
    obtain ⟨r,s,⟨h,w⟩,_,n⟩ := (exactTest em nobody (m:=0) True.intro).mp a
    rcases w with g | g
    · have z : r.winner r.chosen := h.winOK.symm ▸ g
      exact (n ⟨r.chosen,h.chosen,z⟩).elim
    · exact g
  · rintro ⟨D,F,f⟩
    let L : Unit → Family D := fun _ => F
    let A : Unit → SubsetOf D := fun _ _ => True
    have l : Suitable A L := fun _ => ⟨f.1,f.1.top⟩
    obtain ⟨x,_⟩ := f.1.some em f.1.top
    refine ⟨D,Unit,A,_,fun _ _ _ => False,(),x,fun _ => ⟨x,True.intro⟩,
       makeHere l,True.intro,?_⟩
    rintro ⟨y,_,g⟩
    exact f.2 y ((hereBearer em l () y).mp g)

theorem finiteProperty (em : EM) :
    (∀ q, canSay q → ∃ N, short N q) ↔ ¬somewhere := by
  constructor
  · intro h f
    obtain ⟨N,a⟩ := h nobody ((exactNeed em).mpr f)
    exact noShort em N a
  · intro n q h
    have b := enough q (Nat.le_refl _)
    obtain ⟨r,s,⟨l,w⟩,p,v⟩ := (exactTest em q b).mp h
    exact (smallTest em b).mpr ⟨r,s,l,w.elim id (fun k => (n k).elim),p,v⟩

end Cell

#print axioms Cell.nobody
#print axioms Cell.noShort
#print axioms Cell.exactNeed
#print axioms Cell.finiteProperty
