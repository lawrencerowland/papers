import Init

/- The objects are predicates on all subsets, with the three usual
   ultrafilter laws. Classical case splits are a hypothesis in Prop.
   No selection function on arbitrary sets is available. -/
namespace Preimage

abbrev SubsetOf (X : Type) := X → Prop
abbrev Family (X : Type) := SubsetOf X → Prop

def EM : Prop := ∀ p : Prop, p ∨ ¬p
theorem EM.dne (e : EM) {p : Prop} (h : ¬¬p) : p :=
  (e p).elim id (fun a => (h a).elim)
theorem EM.missing (e : EM) {X : Sort u} {p : X → Prop}
    (h : ¬ ∀ x, p x) : ∃ x, ¬ p x :=
  e.dne (fun k => h (fun x => e.dne (fun t => k ⟨x,t⟩)))
theorem EM.fails (e : EM) {p q : Prop} (h : ¬(p → q)) : p ∧ ¬q :=
  ⟨e.dne (fun n => h (fun a => (n a).elim)),fun t => h (fun _ => t)⟩

variable {X Y : Type}
structure Ultra (U : Family X) : Prop where
  up : ∀ {p q}, U p → (∀ x, p x → q x) → U q
  meet : ∀ {p q}, U p → U q → U (fun x => p x ∧ q x)
  neg : ∀ p, U (fun x => ¬p x) ↔ ¬ U p

variable {U : Family X}
theorem Ultra.empty (u : Ultra U) : ¬ U (fun _ => False) :=
  fun h => (u.neg _).mp (u.up h (fun _ a => a.elim)) h

theorem Ultra.top (u : Ultra U) : U (fun _ => True) :=
  u.up ((u.neg _).mpr u.empty) (fun _ _ => True.intro)

theorem Ultra.some (u : Ultra U) (e : EM) {p} (s : U p) : ∃ x, p x :=
  e.dne (fun n => u.empty (u.up s (fun x h => n ⟨x,h⟩)))

theorem Ultra.eqv (u : Ultra U) {p q} (h : ∀ x, p x ↔ q x) : U p ↔ U q :=
  ⟨fun a => u.up a (fun x => (h x).mp),fun a => u.up a (fun x => (h x).mpr)⟩

theorem Ultra.both (u : Ultra U) (p q) : U (fun x => p x ∧ q x) ↔ U p ∧ U q :=
  ⟨fun a => ⟨u.up a (fun _ => And.left),u.up a (fun _ => And.right)⟩,
   fun a => u.meet a.1 a.2⟩

def atPoint (x : X) : Family X := fun p => p x
theorem principal (x : X) : Ultra (atPoint x) :=
  ⟨fun h f => f x h, fun a b => ⟨a,b⟩, fun _ => Iff.rfl⟩

def push (f : X → Y) (U : Family X) : Family Y := fun q => U (fun x => q (f x))

theorem Ultra.pushes (u : Ultra U) (f : X → Y) : Ultra (push f U) :=
  ⟨fun h r => u.up h (fun x => r (f x)),fun a b => u.meet a b,fun _ => u.neg _⟩

def FreeOn (U : Family X) := Ultra U ∧ ∀ x, ¬ U (fun y => y = x)
def Tails (V : Family Nat) := Ultra V ∧ ∀ n, V (fun k => n ≤ k)
def FreeNat : Prop := ∃ V, Tails V

theorem Tails.free {V} (v : Tails V) : FreeOn V := by
  refine ⟨v.1,?_⟩
  intro n h
  apply v.1.empty
  exact v.1.up (v.1.meet (v.2 (n+1)) h)
    (fun i t => Nat.not_succ_le_self n (t.2 ▸ t.1))

theorem FreeOn.tails {V : Family Nat} (v : FreeOn V) : Tails V := by
  refine ⟨v.1,?_⟩
  intro n
  induction n with
  | zero => exact v.1.up v.1.top (fun _ _ => Nat.zero_le _)
  | succ i h =>
    exact v.1.up (v.1.meet h ((v.1.neg _).mpr (v.2 i)))
      (fun j t => Nat.lt_of_le_of_ne t.1 (fun g => t.2 g.symm))

abbrev ListOf (X : Type) := Nat → SubsetOf X
def Descending (B : ListOf X) := ∀ {m n : Nat}, m ≤ n → ∀ x, B n x → B m x
def InhabitedAtEach (B : ListOf X) := ∀ n, ∃ x, B n x
def Extends (B : ListOf X) := ∃ U, Ultra U ∧ ∀ n, U (B n)
def CBPIAt (X : Type) := ∀ B : ListOf X, Descending B → InhabitedAtEach B → Extends B
def CBPI : Prop := ∀ X : Type, CBPIAt X
def first (B : ListOf X) (n : Nat) (x : X) := ∀ i, i < n → B i x

theorem firstFalls (B : ListOf X) : Descending (first B) :=
  fun lt _ h i l => h i (Nat.lt_of_lt_of_le l lt)

theorem Ultra.initial (u : Ultra U) (B : ListOf X) (h : ∀ i, U (B i)) (n : Nat) :
    U (first B n) := by
  induction n with
  | zero => exact u.up u.top (fun _ _ i t => (Nat.not_lt_zero _ t).elim)
  | succ i ih =>
    apply u.up (u.meet ih (h i))
    intro x t j lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | l
    · exact t.2
    · exact t.1 j l

theorem centered (X : Type) :
    CBPIAt X ↔ ∀ B : ListOf X, InhabitedAtEach (first B) → Extends B := by
  constructor
  · intro g B nonempty
    obtain ⟨U,u,d⟩ := g _ (firstFalls B) nonempty
    exact ⟨U,u,fun n => u.up (d (n+1)) (fun _ h => h n (Nat.lt_succ_self _))⟩
  · intro g B fall yes
    apply g
    intro n
    obtain ⟨x,t⟩ := yes n
    exact ⟨x,fun i h => fall (Nat.le_of_lt h) x t⟩

theorem nattails (h : CBPIAt Nat) : FreeNat := by
  exact h (fun i j => i ≤ j) (fun l _ t => Nat.le_trans l t) (fun n => ⟨n,Nat.le_refl _⟩)

end Preimage

#print axioms Preimage.SubsetOf
#print axioms Preimage.Family
#print axioms Preimage.EM
#print axioms Preimage.EM.dne
#print axioms Preimage.EM.missing
#print axioms Preimage.EM.fails
#print axioms Preimage.Ultra
#print axioms Preimage.Ultra.empty
#print axioms Preimage.Ultra.top
#print axioms Preimage.Ultra.some
#print axioms Preimage.Ultra.eqv
#print axioms Preimage.Ultra.both
#print axioms Preimage.atPoint
#print axioms Preimage.principal
#print axioms Preimage.push
#print axioms Preimage.Ultra.pushes
#print axioms Preimage.FreeOn
#print axioms Preimage.Tails
#print axioms Preimage.FreeNat
#print axioms Preimage.Tails.free
#print axioms Preimage.FreeOn.tails
#print axioms Preimage.ListOf
#print axioms Preimage.Descending
#print axioms Preimage.InhabitedAtEach
#print axioms Preimage.Extends
#print axioms Preimage.CBPIAt
#print axioms Preimage.CBPI
#print axioms Preimage.first
#print axioms Preimage.firstFalls
#print axioms Preimage.Ultra.initial
#print axioms Preimage.centered
#print axioms Preimage.nattails
