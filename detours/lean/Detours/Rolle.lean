import Water.Shrink

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour

/-- Ordered contacts with the same contour, including touches. -/
def Contacts (g : ℝ → ℝ) (a l r : ℝ) (k : ℕ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ i, i < k → v i ∈ Icc l r ∧ g (v i) = a) ∧
    ∀ i j, i < j → j < k → v i < v j

variable {g : ℝ → ℝ} {l r a : ℝ} {k : ℕ}

theorem drop_contact (hg : Continuous g) (h : Contacts g a l r (k+1)) :
    Contacts (deriv g) 0 l r k := by
  obtain ⟨v,hv,ho⟩ := h
  have hw (i : ℕ) (hi : i < k) : ∃ u ∈ Ioo (v i) (v (i+1)), deriv g u = 0 :=
    exists_deriv_eq_zero (ho _ _ (Nat.lt_succ_self _) (by omega)) hg.continuousOn
      ((hv i (by omega)).2.trans (hv (i+1) (by omega)).2.symm)
  choose! u hu he using hw
  refine ⟨u,fun i hi => ⟨⟨(hv i (by omega)).1.1.trans (hu i hi).1.le,
    (hu i hi).2.le.trans (hv (i+1) (by omega)).1.2⟩,he i hi⟩,?_⟩
  intro i j hij hj
  have hle : v (i+1) ≤ v j := by
    rcases (show i+1 ≤ j by omega).eq_or_lt with h|h
    · rw [h]
    exact (ho _ _ h (by omega)).le
  exact (hu i (by omega)).2.trans (hle.trans_lt (hu j hj).1)

def FlatOn (g : ℝ → ℝ) (k : ℕ) (M a : ℝ) :=
  ∀ l ∈ strip, ∀ r ∈ strip, l < r → Contacts g a l r k →
  ∀ y ∈ Icc l r, |g y - a| ≤ M * (r-l)^k

theorem flat_step {M : ℝ} (hm : 0 ≤ M) (hg : Differentiable ℝ g)
    (h : FlatOn (deriv g) k M 0) : FlatOn g (k+1) M a := by
  intro l hl r hr hlt hv y hy
  have hd := h l hl r hr hlt (drop_contact hg.continuous hv)
  obtain ⟨v,hv,_⟩ := hv
  obtain ⟨hz,he⟩ := hv 0 (by omega)
  have hbd (t : ℝ) (ht : t ∈ Icc l r) : ‖deriv g t‖ ≤ M * (r-l)^k := by
    simpa only [Real.norm_eq_abs, sub_zero] using hd t ht
  have hq := (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hg t) hbd hz hy
  rw [Real.norm_eq_abs,he,Real.norm_eq_abs] at hq
  rw [pow_succ,← mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left
    (show |y - v 0| ≤ r-l from abs_le.mpr ⟨by linarith [hy.1,hz.2],by linarith [hy.2,hz.1]⟩)
    (mul_nonneg hm (pow_nonneg (sub_nonneg.mpr hlt.le) k)))

theorem line_derivative (F : Plane → ℝ) (hf : ContDiff ℝ ∞ F) (x : ℝ) :
    Differentiable ℝ (fun y : ℝ => F (x,y)) ∧
    deriv (fun y : ℝ => F (x,y)) = fun y => fderiv ℝ F (x,y) (0,1) := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => F (x,z)) (fderiv ℝ F (x,y) (0,1)) y :=
    (hf.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  exact ⟨fun y => (hd y).differentiableAt, funext fun y => (hd y).deriv⟩

theorem on_zero (n : ℕ) (F : Plane → ℝ) (hf : ContDiff ℝ ∞ F) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ strip, FlatOn (fun y => F (x,y)) n M 0 := by
  induction n generalizing F with
  | zero =>
    obtain ⟨M,hM⟩ := frame_compact.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro x hx l hl r hr _ _ y hy
    have hin : (x,y) ∈ frame := by
      rw [← square_eq]
      exact ⟨hx,hl.1.trans hy.1,hy.2.trans hr.2⟩
    rw [pow_zero,mul_one,sub_zero,← Real.norm_eq_abs]
    exact (hM _ hin).trans (le_max_right _ _)
  | succ n ih =>
    have hk : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
    obtain ⟨M,hM,h⟩ := ih (fun z => fderiv ℝ F z (0,1)) (hk.clm_apply contDiff_const)
    refine ⟨M,hM,fun x hx => flat_step hM.le (line_derivative F hf x).1 ?_⟩
    rw [(line_derivative F hf x).2]
    exact h x hx

theorem uniform_contact (n : ℕ) (F : Plane → ℝ) (hf : ContDiff ℝ ∞ F) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ strip, ∀ t, FlatOn (fun y => F (x,y)) (n+1) M t := by
  have hk : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  obtain ⟨M,hM,h⟩ := on_zero n (fun z => fderiv ℝ F z (0,1)) (hk.clm_apply contDiff_const)
  refine ⟨M,hM,fun x hx _ => flat_step hM.le (line_derivative F hf x).1 ?_⟩
  rw [(line_derivative F hf x).2]
  exact h x hx

end Detours
