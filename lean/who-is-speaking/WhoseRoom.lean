import NoExtraMarks
import Steps

/- Change the speaker from a member of type zero to the bearer.
   The very same rooms qualify. Which person can speak changes. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b : Nat}

theorem censusBearer (l : Legal r) (v : r.present s) (p b a : Nat)
    (f : eval r (census m p b a) s) : s = r.chosen ∧ r.chosen.wins := by
  induction a with
  | zero =>
    have j : r.winner s := f
    exact (placeType l _ v).mp (l.winOK ▸ j)
  | succ _ ih => exact ih f.1

theorem roomSpeakers (em : EM) (l : Legal r) (p t a b : Nat) (s : Sign m) :
    eval r (.existsNow (requireAll m p b a)) s ↔
      eval r (.existsNow (census m t b (a+1))) s := by
  constructor
  · rintro ⟨i,y,w⟩
    obtain ⟨g,_,x⟩ := (listMeaning em l p b a i y).mp w
    exact ⟨r.chosen,l.chosen,(censusReads em l g t b _ l.chosen).mpr
      ⟨rfl,fun j h => x j (Nat.le_of_lt_succ h)⟩⟩
  · rintro ⟨i,y,w⟩
    have g := (censusBearer l y t b (a+1) w).2
    have h := ((censusReads em l g t b (a+1) y).mp w).2
    have z := (h 0 (Nat.zero_lt_succ _)).1
    exact ⟨_,z,(listMeaning em l p b a _ z).mpr
      ⟨g,rfl,fun j x => h j (Nat.lt_succ_of_le x)⟩⟩

theorem sameRooms (em : EM) (m p t a b : Nat) :
    synonymous (.existsNow (requireAll m p b a)) (.existsNow (census m t b (a+1))) :=
  agreeAll em (m:=m) (p:=.existsNow (requireAll m p b a))
    (q:=.existsNow (census m t b (a+1))) (accounts _ _ _ _).1 (censusPrice _ _ _ _).1
    (fun _ s l _ => roomSpeakers em l p t a b s)

theorem disjointSpeakers (em : EM) (m p t a b : Nat) :
    ¬ general (.both (requireAll m p b a) (census m t b (a+1))) := by
  intro y
  obtain ⟨r,s,⟨l,_⟩,z,h⟩ := (decideSix (m:=m) (d:=.both (requireAll m p b a)
    (census m t b (a+1))) em ⟨(accounts _ _ _ _).1,(censusPrice _ _ _ _).1⟩).mp y
  have j := ((listMeaning em l p b a s z).mp h.1).2.1
  have k := censusBearer l z t b (a+1) h.2
  exact (Eq.mpr (congrArg Sign.wins (j.symm.trans k.1)) k.2 : False)

theorem forgetSpeaker (N : Nat) (q : Phrase) :
    atSize N (.existsNow q) ↔ atSize N q := by
  constructor
  · rintro ⟨D,W,M,V,i,_,l,h,_,⟨x,a,b⟩,c,w⟩
    exact ⟨D,W,M,V,i,x,l,h,a,b,c,w⟩
  · rintro ⟨D,W,M,V,i,x,l,h,a,b,c,w⟩
    exact ⟨D,W,M,V,i,x,l,h,a,⟨x,a,b⟩,c,w⟩

theorem sameBounds (em : EM) (m p t a b N : Nat) :
    atSize N (requireAll m p b a) ↔ atSize N (census m t b (a+1)) := by
  rw [← forgetSpeaker N (requireAll m p b a),← forgetSpeaker N (census m t b (a+1)),
      boundedTransfer em,boundedTransfer em,sameSizes (sameRooms em m p t a b)]

end Cell

#print axioms Cell.censusBearer
#print axioms Cell.roomSpeakers
#print axioms Cell.sameRooms
#print axioms Cell.disjointSpeakers
#print axioms Cell.forgetSpeaker
#print axioms Cell.sameBounds
