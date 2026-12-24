import MountainPasses.Crossing
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal

namespace MountainPasses

/-! §3, angular measure and the polar Jacobian. We rotate the interval of integration
separately on each circle. No measurable choice of the point of level s is needed. -/

def point (x : ℂ) (r a : ℝ) : ℂ := x + (r : ℂ) * Complex.exp (a * Complex.I)

theorem point_polar (x : ℂ) (r a : ℝ) :
    point x r a = x + Complex.polarCoord.symm (r,a) := by
  simp only [point, Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.exp_mul_I]

theorem point_continuous (x : ℂ) : Continuous (fun p : ℝ × ℝ => point x p.1 p.2) :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const)))

theorem point_periodic (x : ℂ) (r : ℝ) : Function.Periodic (point x r) (2 * π) := by
  intro a
  simp only [point, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    add_mul, Complex.exp_periodic _]

theorem point_mem (x : ℂ) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    point x r a ∈ sphere x r := by
  rw [mem_sphere, dist_eq_norm, point_polar, add_sub_cancel_left,
    Complex.norm_polarCoord_symm, abs_of_nonneg hr]

theorem point_surj {x y : ℂ} {r : ℝ} (hy : y ∈ sphere x r) :
    ∃ a : ℝ, point x r a = y := by
  have hn : ‖y - x‖ = r := by simpa only [dist_eq_norm] using mem_sphere.mp hy
  refine ⟨Complex.arg (y - x), ?_⟩
  rw [point, ← hn, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

private theorem point_deriv (x : ℂ) (r a : ℝ) :
    ∃ w : ℂ, HasDerivAt (point x r) w a ∧ ‖w‖ = |r| := by
  have hd := ((((hasDerivAt_id' a).ofReal_comp.mul_const Complex.I).cexp).const_mul
    (r : ℂ)).const_add x
  exact ⟨_, hd, by simp [Complex.norm_exp_ofReal_mul_I]⟩

variable {f : ℂ → ℝ} {x : ℂ} {s ε r C : ℝ}

theorem angular_estimate (hf : ContDiffOn ℝ 1 f inside) (hr : 0 < r)
    (hi : sphere x r ⊆ inside) (hC : ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ C)
    (a b : ℝ) :
    |f (point x r b) - f (point x r a)| ≤ C * r * |b - a| := by
  have hd (t : ℝ) : ∃ d, HasDerivAt (f ∘ point x r) d t ∧ ‖d‖ ≤ C * r := by
    obtain ⟨w,hw,hwn⟩ := point_deriv x r t
    have ht := point_mem x hr.le t
    have h1 := ((hf.differentiableOn le_rfl).differentiableAt
      (inside_open.mem_nhds (hi ht))).hasFDerivAt
    refine ⟨_, h1.comp_hasDerivAt (f := point x r) t hw, ?_⟩
    refine ((fderiv ℝ f (point x r t)).le_opNorm w).trans ?_
    rw [hwn, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right (hC _ ht) hr.le
  have hbound (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : ‖deriv (f ∘ point x r) t‖ ≤ C * r := by
    obtain ⟨d,hd',hdc⟩ := hd t
    rwa [hd'.deriv]
  have hdiff (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : DifferentiableAt ℝ (f ∘ point x r) t :=
    (hd t).choose_spec.1.differentiableAt
  simpa only [Function.comp_apply, Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      hdiff hbound (mem_univ a) (mem_univ b)

/-- Lower integrals are unchanged by moving the angular cut. -/
theorem angular_shift {g : ℝ → ℝ≥0∞} (hg : Function.Periodic g (2 * π)) (a : ℝ) :
    (∫⁻ t in Ioo (a - π) (a + π), g t) = ∫⁻ t in Ioo (-π) π, g t := by
  haveI : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * π)) ℝ volume :=
    ⟨fun _ _ _ => measure_preimage_add _ _ _⟩
  have hπ : 0 < 2 * π := by positivity
  have he := IsAddFundamentalDomain.setLIntegral_eq
    (isAddFundamentalDomain_Ioc hπ (a - π)) (isAddFundamentalDomain_Ioc hπ (-π))
    g hg.map_vadd_zmultiples
  rw [show a - π + 2 * π = a + π by ring, show -π + 2 * π = π by ring] at he
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := -π) (b := π))]
  exact he

/-- Area as an iterated polar lower integral about an arbitrary centre. -/
theorem polar_area (x : ℂ) {S : Set ℂ} (hs : MeasurableSet S) :
    volume S = ∫⁻ r in Ioi (0:ℝ), ∫⁻ a in Ioo (-π) π,
      ENNReal.ofReal r * S.indicator (1 : ℂ → ℝ≥0∞) (point x r a) := by
  let g := S.indicator (1 : ℂ → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hs
  let F := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (point x p.1 p.2)
  have hF : Measurable F :=
    measurable_fst.ennreal_ofReal.mul (hg.comp (point_continuous x).measurable)
  calc
    volume S = ∫⁻ z, g z := (lintegral_indicator_one hs).symm
    _ = ∫⁻ z, g (x + z) := (lintegral_add_left_eq_self g x).symm
    _ = ∫⁻ p in polarCoord.target, F p := by
      rw [← Complex.lintegral_comp_polarCoord_symm (fun z => g (x + z))]
      simp only [F, point_polar, smul_eq_mul]
    _ = _ := by
      rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod F hF.aemeasurable]

def band (f : ℂ → ℝ) (s ε : ℝ) := disc ∩ f ⁻¹' ball s ε

theorem band_measurable (hf : ContinuousOn f disc) : MeasurableSet (band f s ε) := by
  have hc := hf.preimage_isClosed_of_isClosed disc_closed
    (isOpen_ball (x := s) (ε := ε)).isClosed_compl
  have he : band f s ε = disc \ (disc ∩ f ⁻¹' (ball s ε)ᶜ) := by
    rw [inter_comm disc (f ⁻¹' _), diff_inter_self_eq_diff, preimage_compl, diff_eq, compl_compl]
    rfl
  rw [he]
  exact disc_closed.measurableSet.diff hc.measurableSet

private theorem arc_in_band (hf : ContDiffOn ℝ 1 f inside) (hr : 0 < r)
    (hi : sphere x r ⊆ inside) (hC : 0 < C)
    (hb : ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ C) {a : ℝ} (ha : f (point x r a) = s)
    (t : ℝ) (ht : t ∈ ball a (min π (ε / (C * r)))) : point x r t ∈ band f s ε := by
  refine ⟨inside_subset (hi (point_mem x hr.le _)), ?_⟩
  change f (point x r t) ∈ ball s ε
  rw [mem_ball, Real.dist_eq, ← ha]
  refine (angular_estimate hf hr hi hb a t).trans_lt ?_
  rw [mul_comm]
  apply (lt_div_iff₀ (mul_pos hC hr)).mp
  simpa only [Real.dist_eq] using (lt_min_iff.mp (mem_ball.mp ht)).2

private theorem scaled_arc_width (hr : 0 < r) (he : 0 < ε) (hC : 0 < C) :
    ENNReal.ofReal (2 * ε) * ENNReal.ofReal (min (π * r / ε) (1 / C)) =
    ENNReal.ofReal r * ENNReal.ofReal (2 * min π (ε / (C * r))) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
  congr 1
  rw [← mul_assoc r, mul_min_of_nonneg _ _ (by positivity),
    mul_min_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

/-- The two-sided angular lower bound on any single radius, including the full-circle case. -/
theorem polar_slice (hf : ContDiffOn ℝ 1 f inside) (hr : 0 < r)
    (hi : sphere x r ⊆ inside) (hC : 0 < C) (he : 0 < ε)
    (hb : ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ C)
    (hlevel : ∃ y ∈ sphere x r, f y = s) :
    ENNReal.ofReal (2 * ε) * ENNReal.ofReal (min (π * r / ε) (1 / C)) ≤
      ∫⁻ a in Ioo (-π) π, ENNReal.ofReal r *
        (band f s ε).indicator (1 : ℂ → ℝ≥0∞) (point x r a) := by
  obtain ⟨y,hy,hys⟩ := hlevel
  obtain ⟨a,rfl⟩ := point_surj hy
  let d := min π (ε / (C * r))
  let g := fun t => ENNReal.ofReal r *
    (band f s ε).indicator (1 : ℂ → ℝ≥0∞) (point x r t)
  have hp : Function.Periodic g (2 * π) := (point_periodic x r).comp
    (fun z => ENNReal.ofReal r * (band f s ε).indicator (1 : ℂ → ℝ≥0∞) z)
  have hs : ball a d ⊆ Ioo (a - π) (a + π) := by
    rw [← Real.ball_eq_Ioo]
    exact ball_subset_ball (min_le_left _ _)
  calc
    _ = ENNReal.ofReal r * ENNReal.ofReal (2 * d) := scaled_arc_width hr he hC
    _ = ∫⁻ _ in ball a d, ENNReal.ofReal r := by rw [setLIntegral_const, Real.volume_ball]
    _ = ∫⁻ t in ball a d, g t := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro t ht
      simp only [g, indicator_of_mem (arc_in_band hf hr hi hC hb hys t ht),
        Pi.one_apply, mul_one]
    _ ≤ ∫⁻ t in Ioo (a - π) (a + π), g t := lintegral_mono_set hs
    _ = _ := angular_shift hp a

/-- Polar band bound before dividing by the area of the disc and the band width. -/
theorem polar_band (hf : ContinuousOn f disc) (hc : ContDiffOn ℝ 1 f inside)
    {R : ℝ} (hi : ball x R ⊆ inside) {k : ℝ → ℝ}
    (hk : ∀ r ∈ Ioo 0 R, 0 < k r)
    (hb : ∀ r ∈ Ioo 0 R, ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ k r)
    (hlevel : ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s)
    (he : 0 < ε) :
    ENNReal.ofReal (2 * ε) * (∫⁻ r in Ioo 0 R,
      ENNReal.ofReal (min (π * r / ε) (1 / k r))) ≤ volume (band f s ε) := by
  rw [polar_area x (band_measurable hf), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self (a := 0) (b := R)))
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  exact polar_slice hc hr.1 ((sphere_subset_ball hr.2).trans hi) (hk r hr) he (hb r hr)
    (hlevel r hr.1 hr.2)

end MountainPasses
