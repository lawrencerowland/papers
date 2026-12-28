import CommonDay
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

/- A positive level of a nonnegative observable. -/
def high (f : X → ℝ) (a : ℝ) (x : X) := bit (a ≤ f x)
def miss (f : X → ℝ) (a : ℝ) (x : X) := bit (f x < a)
def posObs (f : X → ℝ) := obs f ∧ ∀ x, 0 ≤ f x

theorem high_nice (d : obs f) (a : ℝ) : obs (high f a) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const d.1)
    measurable_const measurable_const,fun x => ?_⟩
  rw [high,abs_of_nonneg (bit_nonneg _)]
  exact bit_le _

theorem miss_nice (d : obs f) (a : ℝ) : obs (miss f a) := by
  refine ⟨Measurable.ite (measurableSet_lt d.1 measurable_const)
    measurable_const measurable_const,fun x => ?_⟩
  rw [miss,abs_of_nonneg (bit_nonneg _)]
  exact bit_le _

theorem level (d : obs f) (p : 0 < ∫ x, f x ∂μ) :
    ∃ a, 0 < a ∧ 0 < ∫ x, high f a x ∂μ := by
  let a := (∫ x, f x ∂μ) / 2
  have w : 0 < a := half_pos p
  have b : ∀ x, f x ≤ a + high f a x := by
    intro x
    unfold high
    by_cases t : a ≤ f x
    · rw [yes t]
      linarith only [le_abs_self (f x),d.2 x,w]
    rw [no t,add_zero]
    exact le_of_not_ge t
  have u := integral_mono (d.int μ)
    ((integrable_const a).add ((high_nice d a).int μ)) b
  change _ ≤ ∫ x, a + high f a x ∂μ at u
  rw [integral_add (integrable_const a) ((high_nice d a).int μ),int_scalar] at u
  refine ⟨a,w,?_⟩
  dsimp only [a] at u ⊢
  linarith only [u,p]

theorem unit_difference (p : posObs f) (q : posObs g) :
    obs (fun x => f x - g x) := by
  refine ⟨p.1.1.sub q.1.1,fun x => abs_le.mpr ?_⟩
  have l := (le_abs_self _).trans (p.1.2 x)
  have m := (le_abs_self _).trans (q.1.2 x)
  dsimp only
  constructor <;> linarith only [l,m,p.2 x,q.2 x]

theorem prod_cost (p : posObs f) (a : ℝ) (h : 0 < a) (T : X → X)
    (q : κ → ℕ) (x : X) :
    a ^ Fintype.card κ * (1 - ∑ j, miss f a (T^[q j] x)) ≤
      pattern T f q x := by
  by_cases w : ∀ j, a ≤ f (T^[q j] x)
  · have m : ∀ j, miss f a (T^[q j] x) = 0 :=
      fun j => no (not_lt.mpr (w j))
    simp only [m,Finset.sum_const_zero,sub_zero,mul_one]
    have e := Finset.prod_le_prod (f:=fun _ : κ => a) (s:=Finset.univ)
      (fun _ _ => h.le) (fun j _ => w j)
    simpa only [Finset.prod_const,Finset.card_univ] using e
  push_neg at w
  obtain ⟨j,t⟩ := w
  have m : 1 ≤ ∑ j, miss f a (T^[q j] x) := by
    rw [←yes t]
    exact Finset.single_le_sum (f:=fun i => miss f a (T^[q i] x))
      (fun _ _ => bit_nonneg _) (Finset.mem_univ j)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h.le _) (sub_nonpos.mpr m))
    (Finset.prod_nonneg (fun _ _ => p.2 _))

end FiniteSums

#print axioms FiniteSums.high_nice
#print axioms FiniteSums.miss_nice
#print axioms FiniteSums.level
#print axioms FiniteSums.unit_difference
#print axioms FiniteSums.prod_cost
