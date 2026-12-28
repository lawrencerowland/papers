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

/- Cauchy--Schwarz in the state variable after choosing the signs
   of the correlations on a finite window. -/
def signWeight (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem signBound (a : ℝ) : |signWeight a| ≤ 1 := by
  unfold signWeight
  split <;> norm_num

theorem signMul (a : ℝ) : signWeight a * a = |a| := by
  unfold signWeight
  split
  next p => rw [one_mul,abs_of_nonneg p]
  next p => rw [neg_one_mul,abs_of_neg (not_le.mp p)]

theorem mean_times (f : ι → ℝ) (a : ℝ) : mean (fun i => f i * a) = mean f * a := by
  simp only [mul_comm _ a,mean_mul]

theorem int_cauchy (μ : Measure X) [IsProbabilityMeasure μ] (b : obs g) (d : obs f) :
    (∫ x, g x * f x ∂μ)^2 ≤ ∫ x, f x * f x ∂μ := by
  refine (int_sq (b.mul d) μ).trans ?_
  apply integral_mono (((b.mul d).mul (b.mul d)).int _) ((d.mul d).int _)
  intro x
  dsimp only
  have e : (g x)^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using b.2 x)
  rw [← sq, mul_pow,← sq (f x)]
  exact (mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans (by simp)

theorem pair_integral [Nonempty ι] (μ : Measure X) [IsProbabilityMeasure μ]
    {w : ι → X → ℝ} (d : ∀ i, obs (w i)) :
    (∫ x, mean (fun i => w i x) * mean (fun j => w j x) ∂μ) =
       mean (fun i => mean (fun j => ∫ x, w i x * w j x ∂μ)) := by
  have z : ∀ x, mean (fun i => w i x) * mean (fun j => w j x) =
      mean (fun i => mean (fun j => w i x * w j x)) := by
    intro x
    simp only [mean_mul,mean_times]
  simp_rw [z]
  rw [int_mean (fun i x => mean (fun j => w i x * w j x))
    (fun i => (obs.avg (w:=fun j x => w i x * w j x)
       (fun j => (d i).mul (d j))).int μ)]
  exact mean_congr fun i => int_mean (fun j x => w i x * w j x)
    (fun j => ((d i).mul (d j)).int _)

theorem block_CS [Nonempty ι] (μ : Measure X) [IsProbabilityMeasure μ]
    (b : obs g) {w : ι → X → ℝ} (d : ∀ i, obs (w i)) :
    (mean (fun i => |∫ x, g x * w i x ∂μ|)) ^ 2 ≤
      mean (fun i => mean (fun j => |∫ x, w i x * w j x ∂μ|)) := by
  let t := fun i => signWeight (∫ x, g x * w i x ∂μ)
  let q := fun i x => t i * w i x
  have z : ∀ i, obs (q i) := fun i => (obs.cons (signBound _)).mul (d i)
  have key : mean (fun i => |∫ x, g x * w i x ∂μ|) =
      ∫ x, g x * mean (fun i => q i x) ∂μ := by
    simp_rw [←mean_mul]
    rw [int_mean (fun i x => g x * q i x) (fun i => (b.mul (z i)).int _)]
    apply mean_congr
    intro i
    dsimp only [q]
    simp only [mul_left_comm (g _) (t i),integral_mul_left]
    exact (signMul _).symm
  rw [key]
  refine (int_cauchy μ b (obs.avg z)).trans ?_
  rw [pair_integral μ z]
  apply mean_mono
  intro i
  apply mean_mono
  intro j
  have hh : ∀ x, q i x * q j x = (t i * t j) * (w i x * w j x) :=
    fun x => mul_mul_mul_comm _ _ _ _
  simp_rw [hh,integral_mul_left]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (signBound _) (signBound _) (abs_nonneg _) zero_le_one)
    (abs_nonneg _)).trans (by simp)

end FiniteSums

#print axioms FiniteSums.signBound
#print axioms FiniteSums.signMul
#print axioms FiniteSums.mean_times
#print axioms FiniteSums.int_cauchy
#print axioms FiniteSums.pair_integral
#print axioms FiniteSums.block_CS
