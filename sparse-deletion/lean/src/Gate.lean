import Level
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

/- On a finite factor, k marks a set on which the conditional
   probability d of missing the high level is at most ε. The last
   field is the conditional-expectation identity on intersections. -/
structure Gate (μ : Measure X) (T : X → X) (f : X → ℝ)
    (a ε : ℝ) (k d : X → ℝ) : Prop where
  mark : posObs k
  risk : posObs d
  local_bound : ∀ x, k x ≠ 0 → d x ≤ ε
  test : ∀ (n : ℕ) (q : Fin n → ℕ) (j : Fin n),
    (∫ x, pattern T k q x * miss f a (T^[q j] x) ∂μ) =
    ∫ x, pattern T k q x * d (T^[q j] x) ∂μ

variable {k d : X → ℝ}

theorem posObs.pattern_nonneg (w : posObs k) (T : X → X) (q : κ → ℕ) (x : X) :
    0 ≤ pattern T k q x :=
  Finset.prod_nonneg fun _ _ => w.2 _

theorem Gate.limit (s : MeasurePreserving T μ μ) (h : Gate μ T f a ε k d)
    (q : Fin n → ℕ) (j : Fin n) :
    (∫ x, pattern T k q x * miss f a (T^[q j] x) ∂μ) ≤
      ε * ∫ x, pattern T k q x ∂μ := by
  rw [h.test,←integral_mul_left]
  have u := pattern_obs s h.mark.1 q
  apply integral_mono ((u.mul (h.risk.1.shifted s _)).int _) ((u.int μ).const_mul ε)
  intro x
  change pattern T k q x * d (T^[q j] x) ≤ ε * pattern T k q x
  by_cases v : k (T^[q j] x) = 0
  · have b : pattern T k q x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) v
    rw [b,zero_mul,mul_zero]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.local_bound _ v) (h.mark.pattern_nonneg _ _ _)

theorem weight_cost (w : posObs f) (a : ℝ) (h : 0 < a) (u : posObs k) (T : X → X)
    (q : κ → ℕ) (x : X) :
    a ^ Fintype.card κ * (pattern T k q x -
      ∑ j, pattern T k q x * miss f a (T^[q j] x)) ≤ pattern T f q x := by
  have z : pattern T k q x ≤ 1 := by
    unfold pattern
    exact Finset.prod_le_one (fun _ _ => u.2 _) fun _ _ =>
      (le_abs_self _).trans (u.1.2 _)
  have r := mul_le_mul_of_nonneg_left (prod_cost w a h T q x) (u.pattern_nonneg T q x)
  have t := mul_le_of_le_one_left (w.pattern_nonneg T q x) z
  rw [←Finset.mul_sum, ← mul_one_sub, mul_left_comm]
  exact r.trans t

theorem Gate.lower (s : MeasurePreserving T μ μ) (w : posObs f)
    (p : 0 < a) (h : Gate μ T f a ε k d) (q : Fin n → ℕ)
    (b : (n:ℝ) * ε ≤ 1/2) :
    a ^ n * ((∫ x, pattern T k q x ∂μ)/2) ≤ ∫ x, pattern T f q x ∂μ := by
  let W (j : Fin n) (x : X) := pattern T k q x * miss f a (T^[q j] x)
  have u := pattern_obs s h.mark.1 q
  have wi : ∀ j, Integrable (W j) μ := fun j =>
    (u.mul ((miss_nice w.1 _).shifted s (q j))).int _
  have si := integrable_finset_sum Finset.univ (fun j _ => wi j)
  have r := integral_mono (((u.int μ).sub si).const_mul (a ^ Fintype.card (Fin n)))
    ((pattern_obs s w.1 q).int μ) (weight_cost w a p h.mark T q)
  change (∫ x, a ^ Fintype.card (Fin n) * (pattern T k q x -
    ∑ j, W j x) ∂μ) ≤ _ at r
  rw [integral_mul_left,integral_sub (u.int μ) si,integral_finset_sum _ (fun j _ => wi j),
    Fintype.card_fin] at r
  apply le_trans _ r
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg p.le _)
  let m := ∫ x, pattern T k q x ∂μ
  have l : (∑ j, ∫ x, W j x ∂μ) ≤ m/2 := by
    refine (Finset.sum_le_sum (fun j _ => h.limit s q j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    have z : 0 ≤ m := integral_nonneg (h.mark.pattern_nonneg T q)
    exact (mul_le_mul_of_nonneg_right b z).trans (by dsimp only [m]; linarith)
  dsimp only [m] at l
  linarith only [l]

end FiniteSums

#print axioms FiniteSums.posObs.pattern_nonneg
#print axioms FiniteSums.Gate.limit
#print axioms FiniteSums.weight_cost
#print axioms FiniteSums.Gate.lower
