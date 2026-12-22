import Legal

/- A single population realizes the entire table. There are two finite
   slots per signature. Only the chosen repeated signature may use the
   extra slots indexed by D. -/
namespace Cell
open Plan Preimage TheoremIV

variable {D : Type} {m : Nat} {r : Table (Sign m)}
abbrev Seat (m : Nat) (D : Type) := Sign m × (Bool ⊕ D)
def admits (r : Table (Sign m)) (x : Seat m D) :=
  r.present x.1 ∧ (x.2 = .inl false ∨
   (r.more x.1 ∧ (x.2 = .inl true ∨ x.1 = r.chosen)))
def badge (m : Nat) (D : Type) (n : Nat) (x : Seat m D) := light n x.1
def leftSeat (D : Type) (t : Sign m) : Seat m D := (t,.inl false)
def extra (r : Table (Sign m)) (d : D) : Seat m D := (r.chosen,.inr d)

theorem hasSeat (D : Type) (r : Table (Sign m)) (t : Sign m) :
    r.present t ↔ ∃ x : Seat m D, admits r x ∧ x.1 = t :=
  ⟨fun a => ⟨leftSeat D t,⟨a,.inl rfl⟩,rfl⟩,fun ⟨_,a,e⟩ => e ▸ a.1⟩

theorem soleSeat (x : Seat m D) (a : admits r x) (h : ¬r.more x.1) :
    x = leftSeat D x.1 := by
  rcases x with ⟨s,z⟩
  have e : z = .inl false := a.2.elim id (fun k => (h k.1).elim)
  exact congrArg (fun t => (s,t)) e

theorem doubled (D : Type) (h : Legal r) (t : Sign m) :
    r.more t ↔ repeated (admits (D:=D) r) Prod.fst t := by
  constructor
  · intro two
    have a := h.two _ two
    refine ⟨leftSeat D t,(t,.inl true),⟨a,.inl rfl⟩,
       ⟨a,.inr ⟨two,.inl rfl⟩⟩,rfl,rfl,?_⟩
    intro k
    have m1 : (Sum.inl false : Bool ⊕ D) = Sum.inl true := congrArg Prod.snd k
    cases m1
  · rintro ⟨x,y,a,b,e,f,n⟩
    rcases a.2 with v | v
    · rcases b.2 with w | w
      · exact (n (Prod.ext (e.trans f.symm) (v.trans w.symm))).elim
      · exact f ▸ w.1
    · exact e ▸ v.1

theorem principalSeats (D : Type) (h : Legal r) (t : r.chosen.wins) :
    Covers m (admits r) (atPoint (leftSeat D r.chosen)) (badge m D) Prod.fst r := by
  refine ⟨?_,?_,hasSeat D r,doubled D h,⟨⟨h.chosen,.inl rfl⟩,rfl⟩⟩
  · intro n _ x _
    rw [h.lightOK]
    exact Iff.rfl
  · intro x a
    rw [h.winOK]
    change leftSeat D r.chosen = x ↔ x.1.wins
    constructor
    · rintro rfl
      exact t
    · intro v
      have e := h.only x.1 a.1 v
      exact (congrArg (leftSeat D) e.1.symm).trans (soleSeat x a e.2).symm

theorem extraFree {F : Family D} (h : FreeOn F) (r : Table (Sign m)) :
    FreeOn (push (extra r) F) := by
  refine ⟨h.1.pushes _,?_⟩
  rintro ⟨t,b|w⟩ a
  · exact h.1.empty (h.1.up a (fun i e => by
      have k : (Sum.inr i : Bool ⊕ D) = Sum.inl b := congrArg Prod.snd e
      cases k))
  · exact h.2 w (h.1.up a (fun i e => by
      have k : (Sum.inr i : Bool ⊕ D) = Sum.inr w := congrArg Prod.snd e
      cases k
      rfl))

theorem manySeats {F : Family D} (f : FreeOn F) (h : Legal r) (t : ¬r.chosen.wins) :
    Covers m (admits r) (push (extra r) F) (badge m D) Prod.fst r := by
  refine ⟨?_,?_,hasSeat D r,doubled D h,?_⟩
  · intro n _ x _
    rw [h.lightOK]
    exact Iff.rfl
  · intro x a
    rw [h.winOK]
    exact ⟨fun z => ((extraFree f r).2 x z).elim,
      fun z => (t ((placeType h x.1 a.1).mp z).2).elim⟩
  · exact f.1.up f.1.top (fun _ _ =>
      ⟨⟨h.chosen,.inr ⟨h.plural t,.inr rfl⟩⟩,rfl⟩)

end Cell

#print axioms Cell.Seat
#print axioms Cell.admits
#print axioms Cell.badge
#print axioms Cell.leftSeat
#print axioms Cell.extra
#print axioms Cell.hasSeat
#print axioms Cell.soleSeat
#print axioms Cell.doubled
#print axioms Cell.principalSeats
#print axioms Cell.extraFree
#print axioms Cell.manySeats
