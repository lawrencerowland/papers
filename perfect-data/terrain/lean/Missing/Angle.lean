import Paired.Conventions

/-! A uniform quadratic bound at an angular minimum. The estimate uses
only the variation of the first derivative on that very circle. -/
noncomputable section

open Filter MeasureTheory Set Topology Metric MountainPasses
open scoped ContDiff Real ENNReal

namespace Missing

variable {f : ℂ → ℝ} {x : ℂ} {s r M B ε C a R : ℝ}

private theorem speed (x : ℂ) (r t : ℝ) :
    HasDerivAt (point x r) ((point x r t-x)*Complex.I) t := by
  have hd := ((((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).const_mul
    (r : ℂ)).const_add x
  convert hd using 1
  simp [point,mul_comm,mul_left_comm]

private theorem min_control (h : ContDiff ℝ ∞ f) (hM : 0 < M)
    (hr : r ∈ Ioc (0 : ℝ) 1)
    (hb : ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ M*r)
    (hv : ∀ y ∈ sphere x r, ∀ z ∈ sphere x r,
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ M * dist y z)
    {a b d : ℝ} (hm : IsMinOn (f ∘ point x r) univ a)
    (hd : 0 ≤ d) (hh : b ∈ ball a d) :
    |f (point x r b) - f (point x r a)| ≤ 2*M*d^2 := by
  let p := point x r
  let v := fun t => (p t-x)*Complex.I
  let A := fun t => fderiv ℝ f (p t)
  have hp (t : ℝ) : p t ∈ sphere x r := point_mem x hr.1.le t
  have speed_le (t : ℝ) : ‖v t‖ ≤ 1 := by
    rw [show v t = (p t-x)*Complex.I from rfl,norm_mul,Complex.norm_I,mul_one,
      ← dist_eq_norm,mem_sphere.mp (hp t)]
    exact hr.2
  have dp (t : ℝ) : HasDerivAt p (v t) t := speed x r t
  have df (t : ℝ) : HasDerivAt (f ∘ p) (A t (v t)) t :=
    ((h.differentiable (by simp) (p t)).hasFDerivAt).comp_hasDerivAt t (dp t)
  have hz : A a (v a) = 0 := (df a).deriv.symm.trans (hm.isLocalMin univ_mem).deriv_eq_zero
  let J := Icc (a-d) (a+d)
  have estimate (t : ℝ) (ht : t ∈ J) : ‖deriv (f ∘ p) t‖ ≤ 2*M*d := by
    have hpos : |t-a| ≤ d := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hdist : dist (p t) (p a) ≤ d := by
      have hl := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun q _ => (dp q).differentiableAt)
        (fun q _ => (dp q).deriv.symm ▸ speed_le q) (mem_univ a) (mem_univ t)
      rw [Real.norm_eq_abs,one_mul,← dist_eq_norm] at hl
      exact hl.trans hpos
    have hv' : ‖v t - v a‖ ≤ d := by
      unfold v
      rw [← sub_mul, sub_sub_sub_cancel_right,norm_mul,Complex.norm_I,mul_one,← dist_eq_norm]
      exact hdist
    have hA : ‖A a‖ ≤ M := (hb _ (hp a)).trans (mul_le_of_le_one_right hM.le hr.2)
    have hA' : ‖A t - A a‖ ≤ M*d := (hv _ (hp t) _ (hp a)).trans
      (mul_le_mul_of_nonneg_left hdist hM.le)
    rw [(df t).deriv,show A t (v t) = (A t - A a) (v t) + A a (v t - v a) by
      rw [ContinuousLinearMap.sub_apply,map_sub,hz]; ring]
    refine (norm_add_le _ _).trans ?_
    have h₁ := ((A t - A a).le_opNorm (v t)).trans
      (mul_le_mul hA' (speed_le t) (norm_nonneg _) (mul_nonneg hM.le hd))
    have h₂ := ((A a).le_opNorm (v t-v a)).trans
      (mul_le_mul hA hv' (norm_nonneg _) hM.le)
    linarith only [h₁,h₂]
  have hab : |b-a| ≤ d := by simpa [Real.dist_eq] using (mem_ball.mp hh).le
  have ha : a ∈ J := ⟨sub_le_self _ hd,le_add_of_nonneg_right hd⟩
  have hb' : b ∈ J := ⟨by linarith [(abs_le.mp hab).1],by linarith [(abs_le.mp hab).2]⟩
  have he := (convex_Icc (a-d) (a+d)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (df t).differentiableAt) estimate ha hb'
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  refine he.trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hab (by positivity)

private theorem least_angle (h : Continuous f) (x : ℂ) (hr : 0 < r) :
    ∃ w ∈ Icc (-π) π, IsMinOn (f ∘ point x r) univ w := by
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere x r).exists_isMinOn
    ⟨_,point_mem x hr.le 0⟩ h.continuousOn
  obtain ⟨a,ha⟩ := point_surj hy
  obtain ⟨w,hw,hw'⟩ := (point_periodic x r).exists_mem_Ico (by positivity) a (-π)
  refine ⟨w, ⟨hw.1, by linarith [hw.2]⟩, ?_⟩
  intro b _
  simp only [Function.comp_apply, ← hw', ha]
  exact hm (point_mem x hr.le b)

/-- One constant works for all circles in a fixed annulus. -/
theorem arcs (h : ContDiff ℝ ∞ f) (x : ℂ) (ha : 0 < a) (hM : 0 < M) :
    let C := 2*M / (4*M*a^2)^2 + 1
    ∀ r ∈ Icc a 1, sphere x r ⊆ inside →
      (∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ M*r) →
      (∀ y ∈ sphere x r, ∀ z ∈ sphere x r,
        ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ M * dist y z) →
      (∃ y ∈ sphere x r, f y = s) →
      ∀ ε : ℝ, 0 < ε → ε / (4*M*a^2) ≤ π →
      ∃ w : ℝ, ∀ b ∈ ball w (ε / (4*M*r^2)),
        f (point x r b) ∈ Ioo (s-ε) (s+C*ε^2) := by
  let B := 2*M
  have hB : 0 < B := by unfold B; positivity
  let C := B / (4*M*a^2)^2 + 1
  have hC : 0 < C := by unfold C; positivity
  dsimp only
  rintro r hr hi hb hvv ⟨y,hy,hys⟩ ε he _
  have hrp := ha.trans_le hr.1
  obtain ⟨v,rfl⟩ := point_surj hy
  obtain ⟨w,_,hm⟩ := least_angle h.continuous x hrp
  have hv : f (point x r w) ≤ s := by
    rw [← hys]
    exact hm (mem_univ v)
  set d := ε / (4*M*r^2)
  have hd : 0 < d := by unfold d; positivity
  have hda : d ≤ ε / (4*M*a^2) :=
    div_le_div_of_nonneg_left he.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.1 _) (by positivity))
  by_cases hmin : f (point x r w) ≤ s-ε/2
  · have hc : Continuous (f ∘ point x r) :=
      h.continuous.comp ((point_continuous x).comp (continuous_const.prodMk continuous_id))
    obtain ⟨u,hu⟩ := intermediate_value_univ w v hc
      (show s-ε/2 ∈ Icc (f (point x r w)) (f (point x r v)) from
        ⟨hmin, by linarith⟩)
    change f (point x r u) = s-ε/2 at hu
    refine ⟨u,?_⟩
    intro b hbu
    have hb' : |b-u| < d := by simpa [Real.dist_eq] using mem_ball.mp hbu
    have heq : M*r*r*d = ε/4 := by unfold d; field_simp
    have hg := (angular_estimate (h.of_le (m := 1) (by simp)).contDiffOn
      hrp hi hb u b).trans_lt (mul_lt_mul_of_pos_left hb' (by positivity))
    rw [hu,heq,abs_lt] at hg
    exact ⟨by linarith [hg.2],by linarith [hg.1,mul_pos hC (sq_pos_of_pos he)]⟩
  · refine ⟨w,?_⟩
    intro b hbw
    have hmin' : f (point x r w) ≤ f (point x r b) := hm (mem_univ b)
    have hquad := (abs_le.mp (min_control h hM ⟨hrp,hr.2⟩ hb hvv hm hd.le hbw)).2
    have hsmall : B*d^2 < C*ε^2 := by
      calc
        _ ≤ B * (ε / (4*M*a^2))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hda _) hB.le
        _ = B / (4*M*a^2)^2 * ε^2 := by rw [div_pow]; ring
        _ < _ := mul_lt_mul_of_pos_right (lt_add_one _) (sq_pos_of_pos he)
    exact ⟨by linarith,by linarith⟩

end Missing
