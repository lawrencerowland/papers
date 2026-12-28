import Grids
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}
variable {p q : X → ℤ} {f : I → X → ℤ} {G : Tests}

/- On a finite grid, the constructors give integer-valued polynomials
   with no constant term. Division requires an exact identity at *every*
   input, which admits binomial polynomials and excludes rounding. -/
inductive integralPoly (X : Type) [AddCommMonoid X] : (X → ℤ) → Prop
  | linear {p : X → ℤ} (a : ∀ x y, p (x + y) = p x + p y) : integralPoly X p
  | plus {p q : X → ℤ} (s : integralPoly X p) (t : integralPoly X q) :
      integralPoly X (fun x => p x + q x)
  | times {p q : X → ℤ} (s : integralPoly X p) (t : integralPoly X q) :
      integralPoly X (fun x => p x * q x)
  | divide {p q : X → ℤ} (s : integralPoly X p) (d : ℤ) (nz : d ≠ 0)
      (h : ∀ x, p x = d * q x) : integralPoly X q

theorem integralPoly.zero (s : integralPoly X p) : p 0 = 0 := by
  induction s with
  | linear a => simpa using (a 0 0).symm
  | plus _ _ h k => simp only [h,k,add_zero]
  | times _ _ h k => simp only [h,k,zero_mul]
  | divide _ d nz h k => exact (mul_eq_zero.mp ((h 0).symm.trans k)).resolve_left nz

theorem integralPoly.substitute (s : integralPoly X p)
    (v : Y → X) (b : ∀ x y, v (x+y) = v x + v y) :
    integralPoly Y (fun y => p (v y)) := by
  induction s with
  | linear a => exact .linear (fun x y => by rw [b,a])
  | plus _ _ h k => exact .plus h k
  | times _ _ h k => exact .times h k
  | divide _ d nz h k => exact .divide k d nz (fun x => h (v x))

def family (f : I → X → ℤ) := (∀ i, integralPoly X (f i)) ∧ ∃ i, ∀ x, f i x = 0

def togetherAt (f : I → X → ℤ) (k : ℕ) (t : I × Pick k) (w : X × Vec k) :=
  (total w.2 t.2 : ℤ) + f t.1 w.1

def allFolds (f : I → X → ℤ) (J : Type) (t : I × Finset J) (w : J → X) :=
  f t.1 (∑ j ∈ t.2, w j)

theorem add_total (v w : Vec k) (b : Pick k) :
    total (v+w) b = total v b + total w b := by
  simp only [total,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem family.atSums (t : family f) (k : ℕ) : family (togetherAt f k) := by
  obtain ⟨s,i,h⟩ := t
  constructor
  · intro j
    refine integralPoly.plus (.linear ?_) ((s j.1).substitute Prod.fst (fun _ _ => rfl))
    exact fun x y => by simp only [Prod.snd_add,add_total,Nat.cast_add]
  exact ⟨(i,empty k),fun x => by simp [togetherAt,empty_total,h]⟩

theorem family.folds (t : family f) (J : Type) : family (allFolds f J) := by
  obtain ⟨s,i,h⟩ := t
  refine ⟨fun j => (s j.1).substitute (fun v : J → X => ∑ l ∈ j.2, v l) ?_,(i,∅),fun _ => h _⟩
  exact fun v w => by simp only [Pi.add_apply,Finset.sum_add_distrib]

def readAt (A : Set ℕ) (z : ℤ) := ∃ n ∈ A, (n : ℤ) = z

theorem readAt.cast : readAt A n ↔ n ∈ A := by simp [readAt]

theorem readAt.reduce {z : ℤ} (d : readAt (A ∩ B) z) : readAt A z := by
  obtain ⟨m,t,e⟩ := d
  exact ⟨m,t.1,e⟩


end FiniteSums

#print axioms FiniteSums.integralPoly.zero
#print axioms FiniteSums.integralPoly.substitute
#print axioms FiniteSums.add_total
#print axioms FiniteSums.family.atSums
#print axioms FiniteSums.family.folds
#print axioms FiniteSums.readAt.cast
#print axioms FiniteSums.readAt.reduce
