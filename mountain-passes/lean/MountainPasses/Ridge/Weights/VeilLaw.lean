import MountainPasses.Ridge.Weights.Blend

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

namespace Sector

variable {f : ℝ → ℝ} {t s : ℝ} {z : ℂ}

theorem masked_density (g : FiniteScale f) :
    ∃ a > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ → ℝ≥0∞, Measurable u →
      (∀ y ∉ Icc (-a) a, u y = 0) →
      (∫⁻ z, ENNReal.ofReal (veil z) * u (S f z)) = ENNReal.ofReal D * ∫⁻ y, u y := by
  obtain ⟨a,ha,h⟩ := saddle_density g (show (0:ℝ) < 1/2 by norm_num)
  let k := fun r => deriv fade r * coeff f r
  have hr (r) (h : r ∈ radii) : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h.1
  have hc : ContinuousOn k radii := by
    apply fade_der.continuousOn.mul
    exact continuousOn_const.mul (continuousOn_const.mul
      (fun r h => (g.J_smooth (hr r h)).continuousAt.continuousWithinAt))
  have hi : Integrable k (volume.restrict radii) :=
    hc.integrableOn_compact isCompact_Icc
  have hp : 0 ≤ᶠ[ae (volume.restrict radii)] k :=
    (ae_restrict_mem measurableSet_Icc).mono fun r h =>
      mul_nonneg fade_mono.deriv_nonneg (coeff_pos g (hr r h)).le
  refine ⟨a,ha,∫ r in radii,k r,integral_nonneg_of_ae hp,fun u hu ho => ?_⟩
  have he (r) (hr : r ∈ radii) :
      (∫⁻ z in closedBall (0:ℂ) r, u (S f z)) = ENNReal.ofReal (coeff f r) * ∫⁻ y, u y := by
    have hv : (∫⁻ y, u y ∂localLaw f r) = ∫⁻ y in Icc (-a) a, u y ∂localLaw f r :=
      (trim measurableSet_Icc ho).symm
    rw [← lintegral_map hu (S_cont g).measurable]
    change (∫⁻ y, u y ∂localLaw f r) = _
    rw [hv,h r hr.1,lintegral_smul_measure,smul_eq_mul,trim measurableSet_Icc ho]
  rw [veil_integral (fun z => u (S f z)) (hu.comp (S_cont g).measurable),ofReal_integral_eq_lintegral_ofReal hi hp,
    ← lintegral_mul_const'' _ hi.aemeasurable.ennreal_ofReal]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro r hr'
  simp only [he r hr',k,ENNReal.ofReal_mul fade_mono.deriv_nonneg,mul_assoc]

theorem affine_test (h : ℝ) {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ≥0∞) :
    (∫⁻ t, u (h+c*t)) = ENNReal.ofReal c⁻¹ * ∫⁻ y, u y := by
  let l := fun t => h+c*t
  have hd (t) : HasDerivAt l c t := by
    simpa [l] using (((hasDerivAt_id' t).const_mul c).const_add h)
  have hj : Function.Injective l := fun _ _ he => mul_left_cancel₀ hc.ne' (add_left_cancel he)
  have hs : Function.Surjective l := fun y => ⟨(y-h)/c,by
    unfold l; rw [mul_div_cancel₀ _ hc.ne',add_sub_cancel]⟩
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => c) MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hj.injOn u
  rw [image_univ,hs.range_eq,Measure.restrict_univ,abs_of_pos hc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  rw [he,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹),inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one,one_mul]

theorem raised_density (g : FiniteScale f) (h : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ → ℝ≥0∞, Measurable u →
      (∀ y, δ ≤ dist y h → u y = 0) →
      (∫⁻ z, ENNReal.ofReal (veil z) * u (h+c*S f z)) = ENNReal.ofReal D * ∫⁻ y, u y := by
  obtain ⟨a,ha,D,hD,hh⟩ := masked_density g
  refine ⟨c*a,mul_pos hc ha,D*c⁻¹,by positivity,fun u hu ho => ?_⟩
  have hm : Measurable (fun y => u (h+c*y)) :=
    hu.comp (measurable_const.add (measurable_const.mul measurable_id))
  have he (y) (hy : y ∉ Icc (-a) a) : u (h+c*y) = 0 := by
    apply ho
    rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge fun ht => hy (abs_le.mp ht)) hc.le
  rw [hh _ hm he,affine_test h hc u,ENNReal.ofReal_mul hD,mul_assoc]

end Sector
end MountainPasses.Ridge
