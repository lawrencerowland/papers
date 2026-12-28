import Avoiding
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Dynamics.Ergodic.MeasurePreserving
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

/- Bounded, real, pointwise representatives. -/
def obs (f : X → ℝ) := Measurable f ∧ ∀ x, |f x| ≤ 1

theorem obs.int (d : obs f) (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable f μ :=
  (integrable_const (1:ℝ)).mono' d.1.aestronglyMeasurable
    (eventually_of_forall fun x => by rw [Real.norm_eq_abs]; exact d.2 x)

theorem obs.mul (d : obs f) (w : obs g) :
    obs (fun x => f x * g x) := by
  refine ⟨d.1.mul w.1,fun x => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (d.2 x) (w.2 x) (abs_nonneg _) zero_le_one).trans (one_mul _).le

theorem obs.cons (h : |a| ≤ 1) : obs (fun _ : X => a) :=
  ⟨measurable_const,fun _ => h⟩

theorem obs.shifted (d : obs f) (s : MeasurePreserving T μ μ) (m : ℕ) :
    obs (fun x => f (T^[m] x)) :=
  ⟨d.1.comp (s.iterate m).measurable,fun _ => d.2 _⟩

theorem obs.allprod {w : ι → X → ℝ} (d : ∀ i, obs (w i)) :
    obs (fun x => ∏ i, w i x) := by
  refine ⟨Finset.measurable_prod _ fun i _ => (d i).1,fun x => ?_⟩
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => (d i).2 x

theorem mean_abs (w : ι → ℝ) : |mean w| ≤ mean (fun i => |w i|) := by
  simp only [mean,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem obs.avg [Nonempty ι] {w : ι → X → ℝ} (d : ∀ i, obs (w i)) :
    obs (fun x => mean (fun i => w i x)) := by
  refine ⟨(Finset.measurable_sum _ (f:=w) (fun i _ => (d i).1)).div_const _,
    fun x => (mean_abs _).trans ?_⟩
  exact mean_le fun i => (d i).2 x

theorem int_mean (w : ι → X → ℝ) (h : ∀ i, Integrable (w i) μ) :
    (∫ x, mean (fun i => w i x) ∂μ) = mean (fun i => ∫ x, w i x ∂μ) := by
  unfold mean
  rw [integral_div,integral_finset_sum _ (f:=w) (fun i _ => h i)]

theorem int_fixed (s : MeasurePreserving T μ μ) (n : ℕ) (d : Measurable f) :
    (∫ x, f (T^[n] x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map (s.iterate n).measurable.aemeasurable d.aestronglyMeasurable,
    (s.iterate n).map_eq]

theorem int_scalar (μ : Measure X) [IsProbabilityMeasure μ] (a : ℝ) :
    (∫ _x, a ∂μ) = a := by simp [integral_const]

theorem int_le (d : Integrable f μ) (p : ∀ x, f x ≤ a) :
    (∫ x, f x ∂μ) ≤ a :=
  (integral_mono d (integrable_const a) p).trans_eq (int_scalar _ _)

theorem obs.bound (d : obs f) (μ : Measure X) [IsProbabilityMeasure μ] :
    |∫ x, f x ∂μ| ≤ 1 := by
  rw [←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm f).trans
    (int_le (d.int μ).norm (fun x => by rw [Real.norm_eq_abs]; exact d.2 x))

theorem int_sq (d : obs f) (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x * f x ∂μ := by
  let m := ∫ x, f x ∂μ
  have t : (∫ x, (2*m) * f x - m^2 ∂μ) ≤ ∫ x, f x * f x ∂μ := by
    apply integral_mono (((d.int μ).const_mul (2*m)).sub (integrable_const _))
      ((d.mul d).int _)
    intro x
    change 2 * m * f x - m ^ 2 ≤ f x * f x
    linarith only [sq_nonneg (f x - m)]
  rw [integral_sub ((d.int μ).const_mul (2*m)) (integrable_const _),
    integral_mul_left,int_scalar] at t
  change m^2 ≤ ∫ x, f x * f x ∂μ
  change 2*m*m-m^2 ≤ _ at t
  linarith only [t]

end FiniteSums

#print axioms FiniteSums.obs.int
#print axioms FiniteSums.obs.mul
#print axioms FiniteSums.obs.cons
#print axioms FiniteSums.obs.shifted
#print axioms FiniteSums.obs.allprod
#print axioms FiniteSums.mean_abs
#print axioms FiniteSums.obs.avg
#print axioms FiniteSums.int_mean
#print axioms FiniteSums.int_fixed
#print axioms FiniteSums.int_scalar
#print axioms FiniteSums.int_le
#print axioms FiniteSums.obs.bound
#print axioms FiniteSums.int_sq
