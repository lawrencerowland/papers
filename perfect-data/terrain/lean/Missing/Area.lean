import Missing.Angle

/-! Lower area of an unequal band. The choice of the centre of an arc is made
after fixing the radius. It need not depend measurably on the radius. -/

noncomputable section

open Filter MeasureTheory Set Topology Metric MountainPasses
open scoped ContDiff Real ENNReal

namespace Missing

variable {f : ℂ → ℝ} {x : ℂ} {s r M B ε C a R : ℝ}

private theorem slice {S : Set ℂ} (hr : 0 < r) (hM : 0 < M) (he : 0 < ε)
    (hd : ε / (4*M*r^2) ≤ π)
    (hw : ∃ w : ℝ, ∀ b ∈ ball w (ε / (4*M*r^2)), point x r b ∈ S) :
    ENNReal.ofReal (ε / (2*M)) * ENNReal.ofReal r⁻¹ ≤
      ∫⁻ b in Ioo (-π) π, ENNReal.ofReal r *
        S.indicator (1 : ℂ → ℝ≥0∞) (point x r b) := by
  obtain ⟨w,hw⟩ := hw
  let d := ε / (4*M*r^2)
  let g := fun t => ENNReal.ofReal r * S.indicator (1 : ℂ → ℝ≥0∞) (point x r t)
  have hp : Function.Periodic g (2 * π) := (point_periodic x r).comp
    (fun z => ENNReal.ofReal r * S.indicator (1 : ℂ → ℝ≥0∞) z)
  have hs : ball w d ⊆ Ioo (w - π) (w + π) := by
    rw [← Real.ball_eq_Ioo]
    exact ball_subset_ball hd
  calc
    _ = ENNReal.ofReal r * ENNReal.ofReal (2*d) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
      congr 1
      unfold d
      field_simp
      norm_num
    _ = ∫⁻ _ in ball w d, ENNReal.ofReal r := by rw [setLIntegral_const, Real.volume_ball]
    _ = ∫⁻ t in ball w d, g t := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro t ht
      simp only [g, indicator_of_mem (hw t ht), Pi.one_apply, mul_one]
    _ ≤ ∫⁻ t in Ioo (w - π) (w + π), g t := lintegral_mono_set hs
    _ = _ := angular_shift hp w

private theorem log_integral (ha : 0 < a) (haR : a < R) :
    ENNReal.ofReal (Real.log (R/a)) =
      ∫⁻ r in Ioo a R, ENNReal.ofReal r⁻¹ := by
  have h0 : (0 : ℝ) ∉ uIcc a R := by
    rw [uIcc_of_le haR.le]
    exact fun h => ha.not_ge h.1
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a R :=
    intervalIntegrable_inv_iff.mpr (Or.inr h0)
  rw [← integral_inv h0, intervalIntegral.integral_of_le haR.le,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := a) (b := R)).symm]
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le haR.le).mp hi
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := R))]
    with r hr using (inv_nonneg.mpr (ha.trans hr.1).le)

/-- Fix the annulus first. Then one upper width multiplier works at all small scales. -/
theorem annulus (h : ContDiff ℝ ∞ f) (ha : 0 < a) (haR : a < R)
    (hM : 0 < M) (hR : R ≤ 1) (hi : ball x R ⊆ inside)
    (hb : ∀ r ∈ Ioo 0 R, ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ M*r)
    (hv : ∀ y ∈ ball x R, ∀ z ∈ ball x R,
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ M * dist y z)
    (hl : ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s)
    (he : ε ∈ Ioo (0 : ℝ) (π*(4*M*a^2))) :
    let C := 2*M / (4*M*a^2)^2 + 1
    ENNReal.ofReal (ε/(2*M) * Real.log (R/a)) ≤
        volume (disc ∩ f ⁻¹' Ioo (s-ε) (s+C*ε^2)) := by
  let C := 2*M / (4*M*a^2)^2 + 1
  dsimp only
  have hA := arcs (s := s) h x ha hM
  have hep := he.1
  have hε := (div_le_iff₀ (by positivity : 0 < 4*M*a^2)).mpr he.2.le
  have hs : MeasurableSet (disc ∩ f ⁻¹' Ioo (s-ε) (s+C*ε^2)) :=
    disc_closed.measurableSet.inter (h.continuous.measurable measurableSet_Ioo)
  rw [polar_area x hs, ENNReal.ofReal_mul (by positivity), log_integral ha haR,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub : Ioo a R ⊆ Ioi (0:ℝ) := fun _ hr => ha.trans hr.1
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  have hrp := ha.trans hr.1
  have hi' := (sphere_subset_ball hr.2).trans hi
  have hd : ε / (4*M*r^2) ≤ π := le_trans (div_le_div_of_nonneg_left hep.le
    (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.1.le _)
    (by positivity))) hε
  obtain ⟨w,hw⟩ := hA r ⟨hr.1.le, hr.2.le.trans hR⟩ hi' (hb r ⟨hrp,hr.2⟩)
    (fun y hy z hz => hv y (sphere_subset_ball hr.2 hy) z (sphere_subset_ball hr.2 hz))
    (hl r hrp hr.2) ε hep hε
  exact slice hrp hM hep hd ⟨w,fun b hb' =>
    ⟨inside_subset (hi' (point_mem x hrp.le b)), hw b hb'⟩⟩

/-- One upper multiplier and one small-scale threshold work simultaneously
for all the functions, centres and heights. -/
theorem disc_bound (hM : 0 < M) (hR : 0 < R) (hR' : R ≤ 1) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (f : ℂ → ℝ), ContDiff ℝ ∞ f → ∀ (x : ℂ), fderiv ℝ f x = 0 → ball x R ⊆ inside →
        (∀ y ∈ ball x R, ∀ z ∈ ball x R, ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ M * dist y z) →
        ∀ s : ℝ, (∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s) →
          ENNReal.ofReal (L*ε) ≤ volume (disc ∩ f ⁻¹' Ioo (s-ε) (s+C*ε^2)) := by
  let a := R / Real.exp (2*M*L)
  have ha : 0 < a := by unfold a; positivity
  have haR : a < R := div_lt_self hR (Real.one_lt_exp_iff.mpr (by positivity))
  refine ⟨2*M / (4*M*a^2)^2 + 1,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < π*(4*M*a^2) by positivity)] with ε he
  intro g hg p hp hi hv t ht
  have hb (r : ℝ) (hr : r ∈ Ioo (0:ℝ) R) (y : ℂ) (hy : y ∈ sphere p r) :
      ‖fderiv ℝ g y‖ ≤ M*r := by
    have hh := hv y (sphere_subset_ball hr.2 hy) p (mem_ball_self hR)
    rwa [hp,sub_zero,mem_sphere.mp hy] at hh
  have hb' := annulus hg ha haR hM hR' hi hb hv ht he
  have heq : R/a = Real.exp (2*M*L) := by unfold a; field_simp
  rw [heq,Real.log_exp,show ε/(2*M)*(2*M*L) = L*ε by field_simp] at hb'
  exact hb'

end Missing
