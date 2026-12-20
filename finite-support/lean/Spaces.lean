import Symmetries

/- Finite-support function spaces with conjugation. A world is an external
   evaluation index. Neither the world type nor a choice operator is in
   the object language. -/
namespace Punctured
open Cylinders

structure Space where
  car : Type
  act : Perm → car → car
  unit : ∀ x, act Perm.one x = x
  mult : ∀ g h x, act (g.mul h) x = act g (act h x)
  finite : ∀ x, ∃ n, ∀ g : Perm, Fix n g → act g x = x

namespace Space

theorem cancel (B : Space) (g : Perm) (x : B.car) : B.act g.inv (B.act g x) = x := by
  rw [← B.mult,g.leftMul,B.unit]

theorem cancel' (B : Space) (g : Perm) (x : B.car) : B.act g (B.act g.inv x) = x := by
  rw [← B.mult,g.rightMul,B.unit]

theorem inj (B : Space) (g : Perm) (x y : B.car) : B.act g x = B.act g y ↔ x = y := by
  refine ⟨fun e => ?_,fun e => congrArg _ e⟩
  simpa only [cancel] using congrArg (B.act g.inv) e

def plain (α : Type) : Space where
  car := α
  act _ x := x
  unit _ := rfl
  mult _ _ _ := rfl
  finite _ := ⟨0,fun _ _ => rfl⟩

def pair (A B : Space) : Space where
  car := A.car × B.car
  act g x := (A.act g x.1,B.act g x.2)
  unit x := by simp [A.unit,B.unit]
  mult g h x := by simp [A.mult,B.mult]
  finite x := by
    obtain ⟨n,s⟩ := A.finite x.1
    obtain ⟨m,t⟩ := B.finite x.2
    refine ⟨n+m,?_⟩
    intro g h
    simp [s g (smaller h (by omega)),t g (smaller h (by omega))]

abbrev Formula := {p : Pred // Admitted p}

def reindex (g : Perm) (p : Formula) : Formula :=
  ⟨fun w => p.val (g.back w),by
    obtain ⟨n,a⟩ := p.property
    obtain ⟨m,t⟩ := g.revuni n
    exact ⟨m,fun u v h => a _ _ (t u v h)⟩⟩

def sigma : Space where
  car := Formula
  act := reindex
  unit _ := rfl
  mult _ _ _ := rfl
  finite p := by
    obtain ⟨n,h⟩ := (support _).mpr p.property
    exact ⟨n,fun g f => Subtype.eq (funext fun w => propext (h g.inv (invFix f) w))⟩

theorem reindex_go (p : Formula) (g : Perm) (w : World) :
    (reindex g p).val (g.go w) = p.val w := by simp [reindex,g.left]

def Bounded (A B : Space) (f : A.car → B.car) :=
  ∃ n, ∀ g : Perm, Fix n g → ∀ x, f (A.act g x) = B.act g (f x)
abbrev Map (A B : Space) := {f : A.car → B.car // Bounded A B f}

def conjugate (A B : Space) (g : Perm) (f : Map A B) : Map A B :=
  ⟨fun x => B.act g (f.val (A.act g.inv x)), by
    obtain ⟨n,a⟩ := f.property
    obtain ⟨m,t⟩ := g.conj n
    refine ⟨m,?_⟩
    intro h e x
    have r := a _ (t h e) (A.act g.inv x)
    simp only [A.mult,B.mult,cancel'] at r
    simp only [r,cancel']⟩

def arrow (A B : Space) : Space where
  car := Map A B
  act := conjugate A B
  unit f := by
    apply Subtype.eq
    funext x
    change B.act Perm.one (f.val (A.act Perm.one x)) = f.val x
    rw [A.unit,B.unit]
  mult g h f := by
    apply Subtype.eq
    funext x
    simp only [conjugate,Perm.inv_mul,A.mult,B.mult]
  finite f := by
    obtain ⟨n,a⟩ := f.property
    refine ⟨n,?_⟩
    intro g e
    apply Subtype.eq
    funext x
    simp only [conjugate,a g.inv (invFix e),cancel']

theorem application (A B : Space) (g : Perm) (f : Map A B) (x : A.car) :
    (conjugate A B g f).val (A.act g x) = B.act g (f.val x) := by
  simp only [conjugate,cancel]

end Space
end Punctured

#print axioms Punctured.Space.arrow
#print axioms Punctured.Space.application
