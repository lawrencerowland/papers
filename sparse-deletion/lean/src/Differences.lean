import BoxDensities
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter
variable {P Q : Vec r → Prop} {y z : Vec r} {e : Pick r}
variable {f g : ℕ → ℝ} {t : ℝ}

def change (f : ℕ → ℝ) (h n : ℕ) := f (h+n) - f n

/- Degree at most k, by differences on the nonnegative integers. -/
def degree : ℕ → (ℕ → ℝ) → Prop
  | 0,f => ∀ n, f n = f 0
  | k+1,f => ∀ h, degree k (change f h)

theorem degree.const (a : ℝ) (k : ℕ) : degree k (fun _ => a) := by
  induction k generalizing a with
  | zero => exact fun _ => rfl
  | succ _ ih => exact fun _ => ih (a-a)

theorem degree.higher (p : degree k f) : degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    unfold degree at p
    intro h n
    simp only [change,p,sub_self]
  | succ k ih => exact fun h => ih (p h)

theorem degree.add (p : degree k f) (q : degree k g) : degree k (fun n => f n + g n) := by
  induction k generalizing f g with
  | zero =>
    intro n
    exact congrArg₂ HAdd.hAdd (p n) (q n)
  | succ k ih =>
    intro h
    have e : change (fun n => f n + g n) h = fun n => change f h n + change g h n := by
      funext n; unfold change; ring
    rw [e]
    exact ih (p h) (q h)

theorem degree.scale (p : degree k f) (a : ℝ) : degree k (fun n => a * f n) := by
  induction k generalizing f with
  | zero => exact fun n => congrArg (a * ·) (p n)
  | succ k ih =>
    intro h
    have e : change (fun n => a * f n) h = fun n => a * change f h n := by
      funext n; unfold change; ring
    rw [e]
    exact ih (p h)

theorem degree.linear (p : degree k f) : degree (k+1) (fun n => (n:ℝ)*f n) := by
  induction k generalizing f with
  | zero =>
    unfold degree at p
    intro h n
    simp only [change,p,Nat.cast_add,Nat.cast_zero]
    ring
  | succ k ih =>
    intro h
    have e : change (fun n => (n:ℝ)*f n) h =
        fun n : ℕ => (n:ℝ)*change f h n + ((h:ℝ)*change f h n + (h:ℝ)*f n) := by
      funext n; simp only [change,Nat.cast_add];ring
    rw [e]
    exact (ih (p h)).add (((degree.higher (p h)).scale h).add (p.scale h))

theorem monomial (a : ℝ) (k : ℕ) : degree k (fun n => a * (n:ℝ)^k) := by
  apply degree.scale
  induction k with
  | zero => simpa using degree.const 1 0
  | succ k ih =>
    simp only [pow_succ']
    exact ih.linear

end FiniteSums

#print axioms FiniteSums.degree.const
#print axioms FiniteSums.degree.higher
#print axioms FiniteSums.degree.add
#print axioms FiniteSums.degree.scale
#print axioms FiniteSums.degree.linear
#print axioms FiniteSums.monomial
