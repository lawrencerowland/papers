import Observables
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

def corner (T : X → X) (F : Pick r → X → ℝ) (v : Vec r) (x : X) :=
  ∏ e, F e (T^[total v e] x)

def corr (μ : Measure X) (T : X → X) (F : Pick r → X → ℝ) (v : Vec r) :=
  ∫ x, corner T F v x ∂μ

def dbl (T : X → X) (n m : ℕ) (f : X → ℝ) (x : X) :=
  f (T^[n] x) * f (T^[m] x)

theorem corner_obs (s : MeasurePreserving T μ μ) (d : ∀ i, obs (F i)) (v : Vec r) :
    obs (corner T F v) :=
  obs.allprod (w:=fun i x => F i (T^[total v i] x))
    fun i => (d i).shifted s _

theorem corr_le (s : MeasurePreserving T μ μ) (d : ∀ i, obs (F i)) (v : Vec r) :
    |corr μ T F v| ≤ 1 := (corner_obs s d _).bound μ

theorem obs.doubled (d : obs f) (s : MeasurePreserving T μ μ) (n m : ℕ) :
    obs (dbl T n m f) := (d.shifted s n).mul (d.shifted s m)

theorem corner_split (T : X → X) (F : Pick (r+1) → X → ℝ) (n : ℕ) (v : Vec r)
    (x : X) :
    corner T F (put n v) x = corner T (fun i => F (put true i)) v (T^[n] x) *
      corner T (fun i => F (put false i)) v x := by
  unfold corner
  rw [prod_cons]
  simp only [first_total,if_true,Bool.false_eq_true,if_false,zero_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.add_comm,iterate_add_apply]

theorem corner_pair (T : X → X) (F : Pick r → X → ℝ) (n m : ℕ) (v : Vec r)
    (x : X) :
    corner T F v (T^[n] x) * corner T F v (T^[m] x) =
      corner T (fun i => dbl T n m (F i)) v x := by
  unfold corner dbl
  rw [Finset.prod_mul_distrib]
  simp only [←iterate_add_apply,Nat.add_comm n,Nat.add_comm m]

theorem corner_zero (T : X → X) (F : Pick 0 → X → ℝ) (e : Pick 0)
    (v : Vec 0) (x : X) : corner T F v x = F e x := by
  unfold corner
  have h : ∀ i : Pick 0, i = e := fun _ => Subsingleton.elim _ _
  rw [Fintype.prod_eq_single e (fun i b => False.elim (b (h i)))]
  simp [total]

end FiniteSums

#print axioms FiniteSums.corner_obs
#print axioms FiniteSums.corr_le
#print axioms FiniteSums.obs.doubled
#print axioms FiniteSums.corner_split
#print axioms FiniteSums.corner_pair
#print axioms FiniteSums.corner_zero
