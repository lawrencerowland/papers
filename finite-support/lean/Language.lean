import Spaces

/- A semantic interpretation of the simply typed lambda calculus.
   Contexts are finite products. Every variable, application, abstraction
   and listed primitive yields an equivariant map. The binders below
   range over the ENTIRE carrier at the type specified, including arrows.
   The equations explain the denotations. No permutation is a term. -/
namespace Punctured
open Cylinders Space

inductive Ty where
  | e | o | s
  | arr (a b : Ty)

def domain : Ty → Space
  | .e => plain Unit
  | .o => plain Prop
  | .s => sigma
  | .arr a b => arrow (domain a) (domain b)

abbrev Entity := domain .e
abbrev Truth := domain .o
abbrev Attribute := domain (.arr .e .s)

structure Term (Γ A : Space) where
  run : Γ.car → A.car
  eqv : ∀ g x, run (Γ.act g x) = A.act g (run x)

namespace Term
variable {Γ A B : Space}

def identity (A : Space) : Term A A := ⟨id,fun _ _ => rfl⟩

def newest (Γ A : Space) : Term (pair Γ A) A :=
  ⟨fun x => x.2,fun _ _ => rfl⟩

def weaken (f : Term Γ B) (A : Space) : Term (pair Γ A) B :=
  ⟨fun x => f.run x.1,fun g x => f.eqv g x.1⟩

def subst (t : Term A B) (u : Term Γ A) : Term Γ B :=
  ⟨fun x => t.run (u.run x),by intro g x; simp only [u.eqv,t.eqv]⟩

def applyTo (f : Term Γ (arrow A B)) (u : Term Γ A) : Term Γ B :=
  ⟨fun x => (f.run x).val (u.run x), by
    intro g x
    simp only [f.eqv,u.eqv]
    exact application A B g _ _⟩

def abstract (f : Term (pair Γ A) B) : Term Γ (arrow A B) where
  run x := ⟨fun y => f.run (x,y),by
    obtain ⟨n,h⟩ := Γ.finite x
    refine ⟨n,?_⟩
    intro g e y
    simpa only [pair,h g e] using f.eqv g (x,y)⟩
  eqv g x := by
    apply Subtype.eq
    funext y
    change f.run (Γ.act g x,y) = B.act g (f.run (x,A.act g.inv y))
    simpa only [pair,cancel'] using f.eqv g (x,A.act g.inv y)

theorem beta (f : Term (pair Γ A) B) (u : Term Γ A) (x : Γ.car) :
    (applyTo (abstract f) u).run x = f.run (x,u.run x) := rfl

-- An external recipe for truth at a world yields an admitted proposition,
-- provided that it respects simultaneous changes of the environment and world.
def sentence (p : Γ.car → World → Prop)
    (law : ∀ g x w, p (Γ.act g x) (g.go w) ↔ p x w) : Term Γ sigma where
  run x := ⟨p x, by
    obtain ⟨n,h⟩ := Γ.finite x
    apply (support _).mp
    exact ⟨n,fun g a w => by simpa only [h g a] using law g x w⟩⟩
  eqv g x := by
    apply Subtype.eq
    funext w
    apply propext
    change p (Γ.act g x) w ↔ p x (g.back w)
    simpa only [g.right] using law g x (g.back w)

def holds (u : Term Γ sigma) (x : Γ.car) (w : World) := (u.run x).val w

theorem moves (u : Term Γ sigma) (g : Perm) (x : Γ.car) (w : World) :
    holds u (Γ.act g x) (g.go w) = holds u x w := by
  unfold holds
  rw [u.eqv]
  exact reindex_go _ _ _

def bool₂ (op : Prop → Prop → Prop) (p q : Term Γ sigma) : Term Γ sigma :=
  sentence (fun x w => op (holds p x w) (holds q x w))
    (by intro g x w; simp only [moves])

def neg (p : Term Γ sigma) : Term Γ sigma :=
  sentence (fun x w => ¬ holds p x w) (by intro g x w; simp only [moves])

def liftTruth (p : Term Γ Truth) : Term Γ sigma :=
  sentence (fun x _ => p.run x) (by intro g x w; simp only [p.eqv]; rfl)

def truth₂ (op : Prop → Prop → Prop) (p q : Term Γ Truth) : Term Γ Truth :=
  ⟨fun x => op (p.run x) (q.run x),by intro g x; simp only [p.eqv,q.eqv]; rfl⟩

def equality (s t : Term Γ A) : Term Γ Truth :=
  ⟨fun x => s.run x = t.run x,by
    intro g x
    simp only [s.eqv,t.eqv]
    exact propext (A.inj g _ _)⟩

-- R is total. Thus the same operator also interprets global necessity.
def valid (p : Term Γ sigma) : Term Γ Truth where
  run x := ∀ w, holds p x w
  eqv g x := by
    apply propext
    constructor
    · intro h w
      rw [← moves p g x w]
      exact h _
    · intro h w
      have t := moves p g x (g.back w)
      rw [g.right] at t
      rw [t]
      exact h _

def box (p : Term Γ sigma) : Term Γ sigma := liftTruth (valid p)
def diamond (p : Term Γ sigma) : Term Γ sigma := neg (box (neg p))

def all (p : Term (pair Γ A) sigma) : Term Γ sigma :=
  sentence (fun x w => ∀ a : A.car, holds p (x,a) w) (by
    intro g x w
    constructor
    · intro h a
      rw [← moves p g (x,a) w]
      exact h (A.act g a)
    · intro h a
      have t := moves p g (x,A.act g.inv a) w
      change holds p (Γ.act g x,A.act g (A.act g.inv a)) (g.go w) = _ at t
      rw [cancel'] at t
      rw [t]
      exact h _)

def allTruth (p : Term (pair Γ A) Truth) : Term Γ Truth where
  run x := ∀ a : A.car, p.run (x,a)
  eqv g x := by
    apply propext
    constructor
    · intro h a
      have t := p.eqv g (x,a)
      change p.run (Γ.act g x,A.act g a) = p.run (x,a) at t
      rw [← t]; exact h _
    · intro h a
      have t := p.eqv g (x,A.act g.inv a)
      change p.run (Γ.act g x,A.act g (A.act g.inv a)) = p.run (x,A.act g.inv a) at t
      rw [cancel'] at t
      rw [t]; exact h _

-- Actuality is everywhere, so actualist and possibilist quantification
-- coincide on individuals. Constants are also terms in empty contexts.
def constant (Γ : Space) (q : Prop) : Term Γ Truth := ⟨fun _ => q,fun _ _ => rfl⟩
def actual (_ : Term Γ Entity) : Term Γ sigma := liftTruth (constant Γ True)

def positive (f : Term Γ Attribute) : Term Γ sigma :=
  sentence (fun x _ => Pos ((f.run x).val ()).val) (by
    intro g x w
    simp only [f.eqv]
    exact g.inv.carries ((f.run x).val ()).val)

def P (Γ : Space) : Term Γ (arrow Attribute sigma) :=
  abstract (positive (newest Γ Attribute))

end Term
end Punctured

#print axioms Punctured.Term.abstract
#print axioms Punctured.Term.all
#print axioms Punctured.Term.allTruth
#print axioms Punctured.Term.P
