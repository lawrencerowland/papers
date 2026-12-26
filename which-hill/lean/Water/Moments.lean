import Water.Projection

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Scan
open Paired Paired.Sard Paired.Layout

/-! Each degree n projected moment is a polynomial of degree at most
n in the slope. There is no requirement that the slopes be dense. -/

def mixed (f : Plane → ℝ) (i j : ℕ) :=
  ∫ z in frame, z.1^i*z.2^j*f z

def momentPoly (f : Plane → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n+1),
    Polynomial.C ((n.choose j:ℝ)*mixed f (n-j) j) * Polynomial.X^j

variable {f g : Plane → ℝ} {n i j : ℕ} {D : Set ℝ}

theorem mixed_int (hf : Continuous f) (i j : ℕ) :
    IntegrableOn (fun z : Plane => z.1^i*z.2^j*f z) frame :=
  (show Continuous (fun z : Plane => z.1^i*z.2^j*f z) from by fun_prop).continuousOn.integrableOn_compact
    frame_compact

theorem eval_moment (hf : Continuous f) (n : ℕ) (p : ℝ) :
    (momentPoly f n).eval p = projected f n p := by
  let F (j : ℕ) (z : Plane) := (n.choose j:ℝ)*p^j*(z.1^(n-j)*z.2^j*f z)
  have he : (fun z : Plane => (p*z.2+z.1)^n*f z) =
      fun z => ∑ j ∈ Finset.range (n+1), F j z := by
    ext z
    rw [add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    ring
  have hint (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      Integrable (F j) (volume.restrict frame) :=
    (mixed_int hf (n-j) j).const_mul _
  rw [projected,he,integral_finset_sum _ hint,momentPoly,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
    F,integral_const_mul,mixed]
  ring

theorem coeff_moment (f : Plane → ℝ) (hj : j ≤ n) :
    (momentPoly f n).coeff j = (n.choose j:ℝ)*mixed f (n-j) j := by
  rw [momentPoly,Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  simp [Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_of_le hj]

theorem from_polynomial (h : momentPoly f (i+j) = momentPoly g (i+j)) :
    mixed f i j = mixed g i j := by
  have hj : j ≤ i+j := by omega
  have hh := congrArg (fun P : Polynomial ℝ => P.coeff j) h
  dsimp only at hh
  rw [coeff_moment f hj,coeff_moment g hj,Nat.add_sub_cancel] at hh
  exact mul_left_cancel₀ (show ((i+j).choose j:ℝ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos hj).ne') hh

theorem every_moment (hf : Continuous f) (hg : Continuous g) (hd : D.Infinite)
    (he : ∀ p ∈ D, ∀ b, total f p b = total g p b) (i j : ℕ) :
    mixed f i j = mixed g i j := by
  apply from_polynomial
  apply Polynomial.eq_of_infinite_eval_eq
  apply hd.mono
  intro p hp
  change Polynomial.eval p _ = Polynomial.eval p _
  rw [eval_moment hf,eval_moment hg,moment hf,moment hg]
  simp only [he p hp]

def Vanish (f : Plane → ℝ) := ∀ i j, mixed f i j = 0

theorem subtract (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ i j, mixed f i j = mixed g i j) : Vanish (f-g) := by
  intro i j
  simp only [mixed,Pi.sub_apply,mul_sub]
  rw [integral_sub (mixed_int hf i j) (mixed_int hg i j)]
  exact sub_eq_zero.mpr (hm i j)


theorem degree_le (f : Plane → ℝ) (n : ℕ) : (momentPoly f n).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_X_pow]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem finite_moment (hf : Continuous f) (hg : Continuous g) {P : Finset ℝ}
    (he : ∀ p ∈ P, ∀ b, total f p b = total g p b) (hn : i+j < P.card) :
    mixed f i j = mixed g i j := by
  apply from_polynomial
  by_contra ne
  let Q := momentPoly f (i+j) - momentPoly g (i+j)
  have hq : Q ≠ 0 := sub_ne_zero.mpr ne
  have hd : Q.natDegree ≤ i+j := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (degree_le _ _) (degree_le _ _))
  have hroots : P.val ⊆ Q.roots := by
    intro p hp
    apply (Polynomial.mem_roots hq).mpr
    unfold Q
    rw [Polynomial.IsRoot.def,Polynomial.eval_sub,eval_moment hf,eval_moment hg,
      moment hf,moment hg]
    simp only [he p hp,sub_self]
  exact hn.not_ge ((Polynomial.card_le_degree_of_subset_roots hroots).trans hd)

end Water.Scan
