import Feasible

/- The converse to reduction. Every bit of a table can be recovered
   by questions using the same finite stock of marks. -/
namespace Cell
open Preimage Plan

variable {m : Nat} {r : Table (Sign m)}

theorem lightBit (t : Sign m) (i : Fin m) : light i.val t ↔ t.marks i := by
  constructor
  · rintro ⟨j,e,a⟩
    exact Fin.eq_of_val_eq e ▸ a
  · exact fun a => ⟨i,rfl,a⟩

theorem literal (em : EM) (p : Prop) (q : Phrase) (a : uses m q) :
    ∃ d, uses m d ∧ ∀ (r : Table (Sign m)) (t : Sign m), eval r d t ↔ (eval r q t ↔ p) := by
  rcases em p with h | h
  · exact ⟨q,a,fun _ _ => ⟨fun g => ⟨fun _ => h,fun _ => g⟩,fun k => k.mpr h⟩⟩
  · exact ⟨.oppositeOf q,a,fun _ _ => ⟨fun g =>
      ⟨fun k => (g k).elim,fun k => (h k).elim⟩,fun k t => h (k.mp t)⟩⟩

def agreesTo (k : Nat) (t s : Sign m) :=
  ∀ i : Fin m, i.val < k → (t.marks i ↔ s.marks i)

theorem shortWord (em : EM) (s : Sign m) (k : Nat) (b : k ≤ m) :
    ∃ d, uses m d ∧ ∀ (r : Table (Sign m)), Legal r →
        ∀ t, eval r d t ↔ agreesTo k t s := by
  induction k with
  | zero =>
    exact ⟨.yes,True.intro,fun _ _ _ =>
      ⟨fun _ i e => (Nat.not_lt_zero i.val e).elim,fun _ => True.intro⟩⟩
  | succ n ih =>
    obtain ⟨d,a,h⟩ := ih (Nat.le_of_succ_le b)
    let j : Fin m := ⟨n,b⟩
    obtain ⟨e,c,z⟩ := literal em (s.marks j) (.atom n) (m:=m) b
    refine ⟨.both d e,⟨a,c⟩,?_⟩
    intro r l t
    have u : eval r (.atom n) t ↔ t.marks j := by
      change r.tick _ _ ↔ _
      rw [l.lightOK]
      exact lightBit t j
    change (eval r d t ∧ eval r e t) ↔ _
    rw [h r l t,z r t,u]
    constructor
    · rintro ⟨old,fresh⟩ i q
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with g | g
      · have e : i = j := Fin.eq_of_val_eq g
        exact e.symm ▸ fresh
      · exact old i g
    · intro all
      exact ⟨fun i l1 => all i (Nat.lt_succ_of_lt l1),all j (Nat.lt_succ_self n)⟩

def names (s : Sign m) (d : Phrase) :=
  uses m d ∧ ∀ (r : Table (Sign m)), Legal r → ∀ t, eval r d t ↔ t = s

theorem describe (em : EM) (s : Sign m) : ∃ d, names s d := by
  obtain ⟨d,a,h⟩ := shortWord em s m (Nat.le_refl _)
  obtain ⟨e,b,g⟩ := literal em s.wins .bearer (m:=m) True.intro
  refine ⟨.both d e,⟨a,b⟩,?_⟩
  intro r l t
  change (eval r d t ∧ eval r e t) ↔ _
  rw [h r l t,g r t]
  change (agreesTo m t s ∧ (r.winner t ↔ s.wins)) ↔ _
  rw [l.winOK]
  constructor
  · rintro ⟨v,w⟩
    exact sameSign (fun i => v i i.isLt) w
  · rintro rfl
    exact ⟨fun _ _ => Iff.rfl,Iff.rfl⟩

end Cell

#print axioms Cell.lightBit
#print axioms Cell.literal
#print axioms Cell.agreesTo
#print axioms Cell.shortWord
#print axioms Cell.names
#print axioms Cell.describe
