import Cauchy
import Corners
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X} {f g : X → ℝ}

/- The active face can have either first bit. The reverse ordering
   in the false case only needs forward applications of T. -/
variable {H : ℕ}

def energy (μ : Measure X) (T : X → X) (H : ℕ) (f : X → ℝ) : ℝ :=
  mean (fun i : Fin H => mean (fun j : Fin H =>
    |∫ x, dbl T i.val j.val f x ∂μ|))

theorem forward_window [NeZero H] (s : MeasurePreserving T μ μ)
    (d : obs f) (b : obs g) (m : ℕ) :
    (mean (fun i : Fin H => |∫ x, f (T^[m+i.val] x) * g x ∂μ|)) ^ 2 ≤
      energy μ T H f := by
  let w := fun (i : Fin H) x => f (T^[m+i.val] x)
  have z : ∀ i, obs (w i) := fun i => d.shifted s _
  simp_rw [mul_comm _ (g _)]
  refine (block_CS μ b z).trans_eq ?_
  apply mean_congr
  intro i
  apply mean_congr
  intro j
  have u : ∀ x, w i x * w j x = dbl T i.val j.val f (T^[m] x) := by
    intro x
    dsimp only [w,dbl]
    rw [Nat.add_comm m i.val,Nat.add_comm m j.val,iterate_add_apply,iterate_add_apply]
  simp_rw [u]
  rw [int_fixed s m (d.doubled s i.val j.val).1]

theorem reverse_window [NeZero H] (s : MeasurePreserving T μ μ)
    (d : obs f) (b : obs g) (m : ℕ) :
    (mean (fun i : Fin H => |∫ x, f (T^[m+i.val] x) * g x ∂μ|)) ^ 2 ≤
      energy μ T H g := by
  rw [←mean_reindex Fin.revPerm]
  let z := fun x => f (T^[m+(H-1)] x)
  have w : ∀ i : Fin H, (∫ x, f (T^[m+(Fin.revPerm i).val] x) * g x ∂μ) =
      ∫ x, z x * g (T^[i.val] x) ∂μ := by
    intro i
    rw [←int_fixed s i.val ((d.shifted s (m+(Fin.revPerm i).val)).mul b).1]
    have e : m+(Fin.revPerm i).val+i.val = m+(H-1) := by
      change m + i.rev.val + i.val = _
      rw [Fin.val_rev]
      omega
    simp only [←iterate_add_apply,e,z]
  simp_rw [w]
  exact block_CS μ (d.shifted s _) (w:=fun (i : Fin H) x => g (T^[i.val] x))
    (fun _ => b.shifted s _)

def side (F : Pick (r+1) → X → ℝ) (b : Bool) (i : Pick r) := F (put b i)
def child (T : X → X) (F : Pick (r+1) → X → ℝ) (b : Bool) (n m : ℕ)
    (i : Pick r) := dbl T n m (side F b i)

theorem cube_window [NeZero H] (s : MeasurePreserving T μ μ)
    {F : Pick (r+1) → X → ℝ} (d : ∀ i, obs (F i)) (m : ℕ) (v : Vec r) (b : Bool) :
    (mean (fun i : Fin H => |corr μ T F (put (m+i.val) v)|)) ^ 2 ≤
      mean (fun i : Fin H => mean (fun j : Fin H =>
        |corr μ T (child T F b i.val j.val) v|)) := by
  have z : ∀ a, obs (corner T (side F a) v) :=
    fun _ => corner_obs s (fun _ => d _) _
  have w : (mean (fun i : Fin H => |corr μ T F (put (m+i.val) v)|))^2 ≤
      energy μ T H (corner T (side F b) v) := by
    simp only [corr,corner_split]
    cases b
    · exact reverse_window s (z true) (z false) m
    · exact forward_window s (z true) (z false) m
  refine w.trans_eq ?_
  unfold energy
  apply mean_congr
  intro i
  apply mean_congr
  intro j
  simp only [dbl,corner_pair,corr]
  rfl

end FiniteSums

#print axioms FiniteSums.forward_window
#print axioms FiniteSums.reverse_window
#print axioms FiniteSums.cube_window
