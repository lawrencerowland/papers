import Water.Concentration

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Scan
open Paired Paired.Sard Paired.Layout

/-! Tensoring the kernels. All inputs to the estimate use moments of
total degree less than the number of distinct observed slopes. -/

open Polynomial

def test (f : Plane → ℝ) (P Q : Polynomial ℝ) :=
  ∫ z in frame, P.eval z.1 * Q.eval z.2 * f z

variable {f g : Plane → ℝ} {D : Set ℝ} {z : Plane} {k : ℕ}

theorem expand_test (hf : Continuous f) (P Q : Polynomial ℝ) :
    test f P Q =
      ∑ i ∈ Finset.range (P.natDegree+1), ∑ j ∈ Finset.range (Q.natDegree+1),
        (P.coeff i * Q.coeff j) * mixed f i j := by
  let A := Finset.range (P.natDegree+1)
  let B := Finset.range (Q.natDegree+1)
  let F := fun (i j : ℕ) (z : Plane) => (P.coeff i*Q.coeff j) * (z.1^i*z.2^j*f z)
  have hi (i j : ℕ) : Integrable (F i j) (volume.restrict frame) :=
    (mixed_int hf i j).const_mul _
  have he : (fun z : Plane => P.eval z.1 * Q.eval z.2 * f z) =
      (fun z => ∑ i ∈ A, ∑ j ∈ B, F i j z) := by
    ext z
    rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold F;ring
  rw [test,he,integral_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  simp only [F,integral_const_mul,mixed]
  rfl

theorem test_eq (hf : Continuous f) (hg : Continuous g) (P Q : Polynomial ℝ)
    (he : ∀ i j, i + j ≤ P.natDegree + Q.natDegree → mixed f i j = mixed g i j) :
    test f P Q = test g P Q := by
  rw [expand_test hf,expand_test hg]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [he i j (Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]

def window (z : Plane) (k : ℕ) (w : Plane) :=
  kern z.1 k w.1 * kern z.2 k w.2

def sqdist (z w : Plane) := (w.1-z.1)^2 + (w.2-z.2)^2

theorem window_cont (z : Plane) (k : ℕ) : Continuous (window z k) :=
  ((kern_cont z.1 k).comp continuous_fst).mul ((kern_cont z.2 k).comp continuous_snd)

theorem window_nonneg (z : Plane) (k : ℕ) (w : Plane) : 0 ≤ window z k w :=
  mul_nonneg (kern_pos _ _ _) (kern_pos _ _ _)

theorem window_test (f : Plane → ℝ) (z : Plane) (k : ℕ) :
    ∫ w in frame, window z k w * f w = test f ((pulse z.1 k)^4) ((pulse z.2 k)^4) := by
  simp only [window,kern,test,Polynomial.eval_pow]

theorem read_window (hf : Continuous f) (hg : Continuous g)
    (he : ∀ i j, i + j ≤ 16*(2^k-1) → mixed f i j = mixed g i j) (z : Plane) :
    (∫ w in frame, window z k w * (f-g) w) = 0 := by
  have h1 := kern_degree z.1 k
  have h2 := kern_degree z.2 k
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (((window_cont _ _).mul hf).continuousOn.integrableOn_compact frame_compact)
    (((window_cont _ _).mul hg).continuousOn.integrableOn_compact frame_compact),
    window_test,window_test]
  exact sub_eq_zero.mpr (test_eq hf hg _ _ (fun i j h => he i j (by omega)))

theorem window_mass (z : Plane) (k : ℕ) :
    ∫ w in frame, window z k w = weight z.1 k * weight z.2 k := by
  rw [← square_eq,Measure.volume_eq_prod]
  exact setIntegral_prod_mul _ _ _ _

theorem window_pos (hz : z ∈ frame) (k : ℕ) :
    0 < ∫ w in frame, window z k w := by
  rw [window_mass]
  rw [← square_eq] at hz
  exact mul_pos (weight_pos hz.1 k) (weight_pos hz.2 k)

theorem window_spread (hz : z ∈ frame) (k : ℕ) :
    ∫ w in frame, window z k w * sqdist z w ≤
      64*π*(width k)^2 * ∫ w in frame, window z k w := by
  let F (i : ℝ) (x : ℝ) := (x-i)^2*kern i k x
  let G (i : ℝ) := kern i k
  have hh (i : ℝ) : Continuous (F i) :=
    (show Continuous (fun t : ℝ => (t-i)^2) from by fun_prop).mul (kern_cont _ _)
  have hc (i : ℝ) : Continuous (G i) := kern_cont _ _
  have he : (fun w => window z k w * sqdist z w) = (fun w : Plane =>
      F z.1 w.1 * G z.2 w.2 + G z.1 w.1 * F z.2 w.2) := by
    ext w; unfold window sqdist F G;ring
  have hi₁ := (((hh z.1).comp continuous_fst).mul
    ((hc z.2).comp continuous_snd)).continuousOn.integrableOn_compact (μ := volume) frame_compact
  have hi₂ := (((hc z.1).comp continuous_fst).mul
    ((hh z.2).comp continuous_snd)).continuousOn.integrableOn_compact (μ := volume) frame_compact
  simp only [Function.comp_apply] at hi₁ hi₂
  rw [he,integral_add hi₁ hi₂,window_mass,← square_eq,Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (F z.1) (G z.2),setIntegral_prod_mul (G z.1) (F z.2)]
  change spread z.1 k * weight z.2 k + weight z.1 k * spread z.2 k ≤ _
  rw [← square_eq] at hz
  linarith [mul_le_mul_of_nonneg_right (spread_bound hz.1 k) (weight_pos hz.2 k).le,
    mul_le_mul_of_nonneg_left (spread_bound hz.2 k) (weight_pos hz.1 k).le]


theorem weighted_bound {A K : ℝ} (hf : Continuous f) (hz : z ∈ frame)
    (hK : 0 ≤ K) (hbound : ∀ w ∈ frame, f z - A ≤ f w + K*sqdist z w)
    (hzero : ∫ w in frame, window z k w * f w = 0) :
    f z ≤ A + 64*π*K*(width k)^2 := by
  have hi := window_cont z k
  have hd : Continuous (sqdist z) := by unfold sqdist;fun_prop
  have hi1 := (hi.mul hf).continuousOn.integrableOn_compact (μ := volume) frame_compact
  have hi2 := (hi.mul hd).continuousOn.integrableOn_compact (μ := volume) frame_compact
  have hi3 := hi.continuousOn.integrableOn_compact (μ := volume) frame_compact
  have h1 : ∀ w ∈ frame, (f z - A) * window z k w ≤
      window z k w * f w + K * (window z k w * sqdist z w) := by
    intro w hw
    linarith [mul_le_mul_of_nonneg_right (hbound w hw) (window_nonneg z k w)]
  have h := setIntegral_mono_on (hi3.const_mul (f z-A))
    (hi1.add (hi2.const_mul K)) frame_compact.isClosed.measurableSet h1
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi1 (hi2.const_mul K),hzero,zero_add,integral_const_mul] at h
  have h2 := h.trans (mul_le_mul_of_nonneg_left (window_spread hz k) hK)
  apply le_of_mul_le_mul_right _ (window_pos hz k)
  linarith

end Water.Scan
