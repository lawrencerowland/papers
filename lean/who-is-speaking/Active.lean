import Savings

/- A failed saving has semantic consequences throughout the syntax tree.
   In this case every existential is true and no essence holds anywhere. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

def active (r : Table (Sign m)) : Phrase → Prop
  | .atom _ | .yes | .necessary | .bearer => True
  | .both d f => active r d ∧ active r f
  | .can d | .oppositeOf d | .positive d => active r d
  | .existsNow d => eval r (.existsNow d) r.chosen ∧ active r d
  | .essence d => (∀ t, r.present t → ¬eval r (.essence d) t) ∧ active r d

def errands (r : Table (Sign m)) :=
  needed (admits r) (atPoint (leftSeat Empty r.chosen)) (badge m Empty)

theorem allActive (em : EM) (l : Legal r) (g : r.chosen.wins)
    (a : uses m q) (z : ¬idle (admits r) (errands r q)) : active r q := by
  induction q with
  | yes | necessary | atom _ | bearer => exact True.intro
  | oppositeOf _ ih | positive _ ih | can _ ih => exact ih a z
  | both d f hd hf =>
    refine ⟨hd a.1 ?_,hf a.2 ?_⟩
    · rintro ⟨R,p,u⟩
      exact z ⟨R,(partOf _ _).mpr (.inl p),u⟩
    · rintro ⟨R,p,u⟩
      exact z ⟨R,(partOf _ _).mpr (.inr p),u⟩
  | existsNow d ih =>
    refine ⟨em.dne ?_,ih a ?_⟩
    · intro h
      apply z
      refine ⟨_,List.Mem.head _,?_⟩
      rintro C _ ⟨x,w,v⟩
      exact (h ⟨x.1,w.1,(inRow em l g d a x w).mp v⟩).elim
    · rintro ⟨R,p,u⟩
      exact z ⟨R,List.mem_cons_of_mem _ p,u⟩
  | essence d ih =>
    refine ⟨?_,ih a ?_⟩
    · intro t _ h
      apply z
      refine ⟨_,List.Mem.head _,?_⟩
      intro C sub x w v _ y j b
      have k := sub _ w
      have i := h.2.2 x.1 k.1 ((inRow em l g d a x k).mp v)
      have o := h.2.2 y.1 j.1 ((inRow em l g d a y j).mp b)
      have H := h.2.1
      exact (soleSeat y j (o.symm ▸ H)).trans
        ((congrArg (leftSeat Empty) (o.trans i.symm)).trans (soleSeat x k (i.symm ▸ H)).symm)
    · rintro ⟨R,p,u⟩
      exact z ⟨R,List.mem_cons_of_mem _ p,u⟩

theorem savingOrActive (em : EM) (l : Legal r) (g : r.chosen.wins)
    (b : r.present s) (a : uses m q) (v : eval r q s) :
    short (cost q + 1) q ∨ (s ≠ r.chosen ∧ active r q) := by
  rcases em (s = r.chosen ∨ idle (admits r) (errands r q)) with j|j
  · exact .inl (cheaper em (g:=leftSeat Empty r.chosen) ⟨l.chosen,.inl rfl⟩
      ⟨b,.inl rfl⟩ ((inRow em l g q a (leftSeat Empty s) ⟨b,.inl rfl⟩).mpr v)
      (j.imp (congrArg (leftSeat Empty)) id))
  · exact .inr ⟨fun t => j (.inl t),allActive em l g a (fun u => j (.inr u))⟩

end Cell

#print axioms Cell.active
#print axioms Cell.errands
#print axioms Cell.allActive
#print axioms Cell.savingOrActive
