import Cylinders
/- The space of nonzero streams. Symmetries are uniformly continuous in
   both directions for finite prefixes, and preserve the missing end (zero).
   Compare Benzmüller, arXiv:2609.36279v5, Example 21, and Lindheim,
   doi:10.5281/zenodo.23795768, K18. Unconditional bit flips cannot
   be used here: they can land on zero or move the positivity test. -/
namespace Punctured
open Cylinders

def Uniform (f : World → World) :=
  ∀ n, ∃ m, ∀ u v, Agree m u v → Agree n (f u) (f v)
def AtZero (f : World → World) :=
  ∀ n, ∃ m, ∀ u, Zeros m u → Zeros n (f u)

structure Perm where
  go : World → World
  back : World → World
  left : ∀ x, back (go x) = x
  right : ∀ x, go (back x) = x
  uni : Uniform go
  revuni : Uniform back
  zero : AtZero go
  revzero : AtZero back

def Fix (n : Nat) (g : Perm) := ∀ w, Agree n (g.go w) w

theorem smaller {m n : Nat} {g : Perm} (h : Fix m g) (l : n ≤ m) : Fix n g :=
  fun w i hi => h w i (by omega)

theorem uni_comp {f g : World → World} (a : Uniform f) (b : Uniform g) :
    Uniform (fun w => f (g w)) := by
  intro n
  obtain ⟨k,h⟩ := a n
  obtain ⟨m,t⟩ := b k
  exact ⟨m,fun u v e => h _ _ (t u v e)⟩

theorem zero_comp {f g : World → World} (a : AtZero f) (b : AtZero g) :
    AtZero (fun w => f (g w)) := by
  intro n
  obtain ⟨k,h⟩ := a n
  obtain ⟨m,t⟩ := b k
  exact ⟨m,fun u e => h _ (t u e)⟩

namespace Perm
def one : Perm where
  go := id
  back := id
  left _ := rfl
  right _ := rfl
  uni n := ⟨n,fun _ _ h => h⟩
  revuni n := ⟨n,fun _ _ h => h⟩
  zero n := ⟨n,fun _ h => h⟩
  revzero n := ⟨n,fun _ h => h⟩

def inv (g : Perm) : Perm :=
  ⟨g.back,g.go,g.right,g.left,g.revuni,g.uni,g.revzero,g.zero⟩

def mul (g h : Perm) : Perm where
  go w := g.go (h.go w)
  back w := h.back (g.back w)
  left w := by simp only [g.left,h.left]
  right w := by simp only [h.right,g.right]
  uni := uni_comp g.uni h.uni
  revuni := uni_comp h.revuni g.revuni
  zero := zero_comp g.zero h.zero
  revzero := zero_comp h.revzero g.revzero

theorem inv_inv (g : Perm) : g.inv.inv = g := rfl
theorem inv_mul (g h : Perm) : (g.mul h).inv = h.inv.mul g.inv := rfl

theorem ext {g h : Perm} (a : ∀ w, g.go w = h.go w)
    (b : ∀ w, g.back w = h.back w) : g = h := by
  rcases g with ⟨f,i,_,_,_,_,_,_⟩
  rcases h with ⟨f',i',_,_,_,_,_,_⟩
  have ef : f = f' := funext a
  have ei : i = i' := funext b
  subst f'; subst i'
  rfl

theorem leftMul (g : Perm) : g.inv.mul g = one := ext g.left g.left
theorem rightMul (g : Perm) : g.mul g.inv = one := ext g.right g.right

theorem conj (g : Perm) (n : Nat) :
    ∃ m, ∀ h : Perm, Fix m h → Fix n (g.inv.mul (h.mul g)) := by
  obtain ⟨m,t⟩ := g.revuni n
  refine ⟨m,fun h e w => ?_⟩
  have q := t _ _ (e (g.go w))
  rw [g.left] at q
  exact q

theorem carries (g : Perm) (p : Pred) :
    Pos (fun w => p (g.go w)) ↔ Pos p := by
  constructor
  · rintro ⟨n,f⟩
    obtain ⟨m,h⟩ := g.revzero n
    refine ⟨m,fun w q => ?_⟩
    have k := f (g.back w) (h w q)
    simpa only [g.right] using k
  · rintro ⟨n,f⟩
    obtain ⟨m,h⟩ := g.zero n
    exact ⟨m,fun w q => f _ (h w q)⟩
end Perm

theorem invFix {n : Nat} {g : Perm} (h : Fix n g) : Fix n g.inv := by
  intro w i hi
  have t := h (g.back w) i hi
  rw [g.right] at t
  exact t.symm

-- Toggle the coordinates in mask b only if the control bit is 1.
-- The control bit itself is left untouched.
def shear (k : Nat) (b : Nat → Bool) (e : b k = false) (w : World) : World :=
  ⟨fun i => xor (w.val i) (w.val k && b i), by
    cases h : w.val k with
    | false =>
      obtain ⟨j,hj⟩ := w.property
      exact ⟨j,by simp [h,hj]⟩
    | true => exact ⟨k,by simp [h,e]⟩⟩

theorem involution (k : Nat) (b : Nat → Bool) (e : b k = false) (w : World) :
    shear k b e (shear k b e w) = w := by
  apply Subtype.eq
  funext i
  simp [shear,e,Bool.xor_assoc]

def switch (k : Nat) (b : Nat → Bool) (e : b k = false) : Perm :=
  let u : Uniform (shear k b e) := by
    intro n
    refine ⟨n+k+1,?_⟩
    intro x y a i hi
    simp [shear,a i (by omega),a k (by omega)]
  let z : AtZero (shear k b e) := by
    intro n
    refine ⟨n+k+1,?_⟩
    intro x a i hi
    simp [shear,a i (by omega),a k (by omega)]
  ⟨_,_,involution k b e,involution k b e,u,u,z,z⟩

theorem send {n : Nat} (x y : World) (a : Agree n x y)
    (k : Nat) (h : x.val k = true) (j : y.val k = true) :
    ∃ g : Perm, Fix n g ∧ g.go x = y := by
  let b : Nat → Bool := fun i => xor (x.val i) (y.val i)
  have e : b k = false := by simp [b,h,j]
  refine ⟨switch k b e,?_,?_⟩
  · intro w i hi
    simp [switch,shear,b,a i hi]
  · apply Subtype.eq
    funext i
    simp [switch,shear,b,h,← Bool.xor_assoc]

-- Use the union as an intermediate stream, so each move has a 1 in common.
theorem support (p : Pred) :
    (∃ n, ∀ g : Perm, Fix n g → ∀ w, p (g.go w) ↔ p w) ↔ Admitted p := by
  constructor
  · rintro ⟨n,f⟩
    refine ⟨n,?_⟩
    intro u v a
    obtain ⟨i,hi⟩ := u.property
    obtain ⟨j,hj⟩ := v.property
    let t : World := ⟨fun k => u.val k || v.val k,i,by simp [hi]⟩
    have ut : Agree n u t := fun k hk => by simp [t,a k hk]
    have vt : Agree n v t := fun k hk => by simp [t,a k hk]
    obtain ⟨g,e,b⟩ := send u t ut i hi (by simp [t,hi])
    obtain ⟨h,d,c⟩ := send v t vt j hj (by simp [t,hj])
    have gu := f g e u
    have hv := f h d v
    rw [b] at gu
    rw [c] at hv
    exact gu.symm.trans hv
  · rintro ⟨n,f⟩
    exact ⟨n,fun _ h w => f _ _ (h w)⟩

end Punctured
#print axioms Punctured.support
#print axioms Punctured.Perm.carries
