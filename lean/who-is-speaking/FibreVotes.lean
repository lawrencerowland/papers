import Votes

/- Herrlich, Howard and Keremedis (2016), Theorem 4(iii), with each
   fibre represented by a predicate on one space X. The temporary
   sample gives an entry only where a finite demand has been imposed.
   No simultaneous choice of points is assumed. -/
namespace Preimage
variable {X I : Type}

abbrev Samples (X : Type) := Nat → Option X

def chosen (A : ListOf X) (i : Nat) (z : Samples X) (x : X) :=
  z i = some x ∧ A i x

def present (A : ListOf X) (i : Nat) (z : Samples X) :=
  ∃ x, chosen A i z x

theorem finiteFill {A : ListOf X} (h : InhabitedAtEach A) :
    InhabitedAtEach (first (present A)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => none,fun i t => (Nat.not_lt_zero i t).elim⟩
  | succ k ih =>
    obtain ⟨z,p⟩ := ih
    obtain ⟨x,t⟩ := h k
    refine ⟨fun j => if j = k then some x else z j,?_⟩
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | g
    · exact ⟨x,if_pos rfl,t⟩
    · obtain ⟨y,u,v⟩ := p i g
      exact ⟨y,(if_neg (Nat.ne_of_lt g)).trans u,v⟩

/- Read an ultrafilter through a functional relation which is defined
   almost everywhere. This also handles later uses of a least number
   that is specified relationally in Prop. -/
def via (r : X → I → Prop) (U : Family X) : Family I :=
  fun p => U (fun x => ∃ i, r x i ∧ p i)

theorem through {U : Family X} (u : Ultra U) (r : X → I → Prop)
    (total : U (fun x => ∃ i, r x i))
    (one : ∀ x i j, r x i → r x j → i = j) : Ultra (via r U) := by
  constructor
  · intro p q t f
    apply u.up t
    rintro x ⟨i,y,v⟩
    exact ⟨i,y,f i v⟩
  · intro p q t s
    apply u.up (u.meet t s)
    rintro x ⟨⟨i,y,v⟩,j,z,w⟩
    exact ⟨i,y,v,(one x i j y z).symm ▸ w⟩
  · intro p
    constructor
    · intro t s
      apply u.empty
      apply u.up (u.meet t s)
      rintro x ⟨⟨i,y,v⟩,j,z,w⟩
      exact v ((one x i j y z).symm ▸ w)
    · intro h
      apply u.up (u.meet total ((u.neg _).mpr h))
      rintro x ⟨⟨i,y⟩,n⟩
      exact ⟨i,y,fun a => n ⟨i,y,a⟩⟩

def Supported (A : I → SubsetOf X) :=
  ∃ L : I → Family X, ∀ i, Ultra (L i) ∧ L i (A i)

def Simultaneous := ∀ (X : Type) (A : ListOf X), InhabitedAtEach A → Supported A

theorem manyOfOne (A : ListOf X) {U : Family (Samples X)}
    (u : Ultra U) (given : ∀ i, U (present A i)) : Supported A := by
  refine ⟨fun i => via (chosen A i) U,?_⟩
  intro i
  constructor
  · apply through u _ (given i)
    intro z x y t s
    exact Option.some.inj (t.1.symm.trans s.1)
  · apply u.up (given i)
    rintro z ⟨x,w⟩
    exact ⟨x,w,w.2⟩

theorem theorem4iii (cb : CBPI) : Simultaneous := by
  intro X A h
  obtain ⟨U,u,k⟩ := (centered _).mp (cb (Samples X)) (present A) (finiteFill h)
  exact manyOfOne A u k

end Preimage

#print axioms Preimage.Samples
#print axioms Preimage.chosen
#print axioms Preimage.present
#print axioms Preimage.finiteFill
#print axioms Preimage.via
#print axioms Preimage.through
#print axioms Preimage.Supported
#print axioms Preimage.Simultaneous
#print axioms Preimage.manyOfOne
#print axioms Preimage.theorem4iii
