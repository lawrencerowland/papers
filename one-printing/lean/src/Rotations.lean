import Limits

/- Move in either direction along a permutation. A partial
   matching keeps all labels and all relative positions up to
   cutoffs d-1 and d, respectively. No finiteness of the alphabet is used. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}

structure Motion (X : Type) where
  go : X → ℤ → X
  zero : ∀ x, go x 0 = x
  add : ∀ x d z, go (go x d) z = go x (d+z)

variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

theorem shift : S.go x d = S.go y z ↔ S.go x (d-z) = y := by
  constructor
  · intro e
    rw [sub_eq_add_neg,←S.add,e,S.add,show z+ -z=0 by omega,S.zero]
  intro e
  rw [←e,S.add,sub_add_cancel]

theorem swap : S.go x d = y ↔ S.go y (-d) = x := by
  constructor
  · rintro rfl
    rw [S.add,show d+ -d=0 by omega,S.zero]
  rintro rfl
  rw [S.add,show -d+d=0 by omega,S.zero]

def close (d z : ℤ) := -d ≤ z ∧ z ≤ d

theorem reduced (a : close d t) (l : d ≤ z) : close z t := by unfold close at *;omega
theorem opposite (a : close d t) : close d (-t) := by unfold close at *;omega
theorem plus (a : close d t) (b : close d u) : close (2*d) (t+u) := by unfold close at *;omega
theorem minus (a : close d t) (b : close d u) : close (2*d) (t-u) := by unfold close at *;omega

def alike (S : Motion X) (f g : X → ℕ) (d : ℤ) (x y : X) :=
  ∀ z, close d z → f (S.go x z) = g (S.go y z)

def fits (S : Motion X) (f g : X → ℕ) (d : ℤ) (A : Set (X × X)) :=
  (∀ e ∈ A, alike S f g (d-1) e.1 e.2) ∧
  ∀ e ∈ A, ∀ l ∈ A, ∀ z, close d z → (S.go e.1 z = l.1 ↔ S.go e.2 z = l.2)

def near_pair (S : Motion X) (A : Set (X × X)) (d : ℤ) (x y : X) :=
  ∃ e ∈ A, ∃ z, close d z ∧ S.go e.1 z = x ∧ S.go e.2 z = y

theorem neighbours (a : fits S f g (2*d) A) (e : near_pair S A d x y) :
    alike S f g (d-1) x y := by
  obtain ⟨q,l,z,h,rfl,rfl⟩ := e
  intro u c
  rw [S.add,S.add]
  exact a.1 q l _ (by unfold close at *;omega)

theorem bijective_here (a : fits S f g (2*d) A)
    (e : near_pair S A d x y) (p : near_pair S A d w1 w2) :
    (x = w1 ↔ y = w2) := by
  obtain ⟨q,l,z,h,rfl,rfl⟩ := e
  obtain ⟨r,v,u,b,rfl,rfl⟩ := p
  rw [shift,shift]
  exact a.2 q l r v _ (minus h b)

end Return.Circles.Inspection

/- A permutation of the set of potential next choices must
   preserve both labels nearby and proximity to earlier choices.
   All cycles under consideration have the same period on the two
   sides of the game. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

def samePeriod (S : Motion X) := ∀ x y z, S.go x z = x ↔ S.go y z = y

end Return.Circles.Inspection

/- Turn the wheel by any integer number of places. Its labels
   can have a smaller period than the wheel itself. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

instance finiteStarts : Finite (Starts b) := (Set.finite_Ico 0 (b:ℤ)).to_subtype

def turn (b : ℕ) : Motion (Starts b) where
  go x z := ⟨(x.val+z)%b,by
    have h : 0 < (b:ℤ) := lt_of_le_of_lt x.property.1 x.property.2
    exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩⟩
  zero x := Subtype.ext (by simpa using Int.emod_eq_of_lt x.property.1 x.property.2)
  add x d z := Subtype.ext (by
    change ((x.val+d)%(b:ℤ)+z)%b = (x.val+(d+z))%b
    rw [Int.emod_add_emod,add_assoc])

theorem reaches (x y : Starts b) : (turn b).go x (y.val-x.val) = y := by
  apply Subtype.ext
  change (x.val+(y.val-x.val))%(b:ℤ) = y.val
  rw [show x.val+(y.val-x.val) = y.val by omega]
  exact Int.emod_eq_of_lt y.property.1 y.property.2

theorem same (b : ℕ) : samePeriod (turn b) := by
  have c : ∀ x y : Starts b, ∀ z, (turn b).go x z = x → (turn b).go y z = y := by
    intro x y z a
    calc
      _ = (turn b).go ((turn b).go x (y.val-x.val)) z := by rw [reaches]
      _ = (turn b).go ((turn b).go x z) (y.val-x.val) := by
        rw [(turn b).add,(turn b).add,add_comm]
      _ = y := by rw [a,reaches]
  exact fun x y z => ⟨c x y z,c y x z⟩

def rotate (S : Motion X) (d : ℤ) : Equiv.Perm X where
  toFun x := S.go x d
  invFun x := S.go x (-d)
  left_inv x := by simp [S.add,S.zero]
  right_inv x := by simp [S.add,S.zero]

def label (B : Budget) (M : Script) (i : ℕ) (t : Starts (B i)) := M i t.val

theorem read_at (h : respects B M) (i : ℕ) (t : Starts (B i)) (z : ℤ) :
    label B M i ((turn (B i)).go t z) = M i (t.val+z) :=
  cycle_entry h i (t.val+z)

end Return.Circles.Inspection

#print axioms Return.Circles.Inspection.shift
#print axioms Return.Circles.Inspection.swap
#print axioms Return.Circles.Inspection.reduced
#print axioms Return.Circles.Inspection.opposite
#print axioms Return.Circles.Inspection.plus
#print axioms Return.Circles.Inspection.minus
#print axioms Return.Circles.Inspection.neighbours
#print axioms Return.Circles.Inspection.bijective_here
#print axioms Return.Circles.Inspection.reaches
#print axioms Return.Circles.Inspection.same
#print axioms Return.Circles.Inspection.read_at
