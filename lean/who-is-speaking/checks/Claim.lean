import Standing
open Cell Plan Preimage TheoremIV

-- Each statement may have a different speaker.
example (em : EM) (m p t a b : Nat) {D W : Type} (M : Model D W) (h : six M)
    (V : Nat → Property D W) (i : W) (x : D) (hx : M.E x i) :
    (∃ y, M.E y i ∧ interpret M V (requireAll m p b a) y i) ↔
    (∃ z, M.E z i ∧ interpret M V (census m t b (a+1)) z i) :=
  sameRooms em m p t a b M h V i x hx

example (em : EM) (m p t a b : Nat) :
    ¬ general (.both (requireAll m p b a) (census m t b (a+1))) :=
  disjointSpeakers em m p t a b

-- The five-person case rules out agreement through two empty sets.
example (em : EM) : atSize 5 (requireAll 1 0 2 1) ∧ atSize 5 (census 1 0 2 2) :=
  ⟨(sameFive em).2.2.1, (sameFive em).2.2.2.1⟩
