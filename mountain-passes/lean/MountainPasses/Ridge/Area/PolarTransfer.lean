import MountainPasses.Ridge.Area.Stretch

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

theorem polar_half (h : ℝ → ℝ≥0∞) :
    2 * (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * h r) =
      ∫⁻ s in Ioi (0:ℝ), h (√s) := by
  have hi : (fun r : ℝ => r^2) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact sq_pos_of_pos (show 0 < r from hr)
    · exact fun hs => ⟨√s,Real.sqrt_pos.mpr hs,Real.sq_sqrt (le_of_lt hs)⟩
  have hinj : InjOn (fun r : ℝ => r^2) (Ioi 0) := by
    intro x hx y hy he
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp he
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*r) r := by
    simpa using (hasDerivAt_id' r).pow 2
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r => 2*r) measurableSet_Ioi
    (fun r _ => (hd r).hasDerivWithinAt) hinj (fun s => h (√s))
  rw [hi] at he
  rw [he,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 2*r),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat,Real.sqrt_sq hp.le,mul_assoc]

theorem polar_sq (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    2*(∫⁻ z, g z) = ∫⁻ t in Ioo (-π) π, ∫⁻ s in Ioi (0:ℝ), g (point 0 (√s) t) := by
  let F := fun p : XY => ENNReal.ofReal p.1 * g (point 0 p.1 p.2)
  have hF : Measurable F :=
    measurable_fst.ennreal_ofReal.mul (hg.comp (point_continuous 0).measurable)
  have eq : (∫⁻ z, g z) = ∫⁻ p in polarCoord.target, F p := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    simp only [F,point_polar,smul_eq_mul,zero_add]
  rw [eq,polarCoord_target,Measure.volume_eq_prod,setLIntegral_prod_symm _ hF.aemeasurable,
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  exact lintegral_congr fun t => polar_half (fun r => g (point 0 r t))

theorem point_sq {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : ‖point 0 (√s) t‖^2 = s := by
  rw [point_polar,zero_add,Complex.norm_polarCoord_symm,sq_abs,Real.sq_sqrt hs]

namespace Shell

variable {c : ℝ}

theorem expand_point (hc : c ∈ Ioo (0:ℝ) 1) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    expand c (point 0 (√s) t) = point 0 (√(sigma c s)) t := by
  have he : factor c s * (√s) = √(sigma c s) := by
    rw [← factor_sq hc hs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (factor_pos hc _).le]
  rw [expand,point_sq hs,← he]
  simp only [point,zero_add, Complex.real_smul,Complex.ofReal_mul,mul_assoc]

theorem rescale (hc : c ∈ Ioo (0:ℝ) 1) (h : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (weight c s)*h (sigma c s)) =
      ∫⁻ s in Ioi (0:ℝ), h s := by
  have hi : sigma c '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact sigma_positive hc hr
    · intro hs
      refine ⟨rho c s,?_,sigma_rho hc s⟩
      change 0 < rho c s
      rw [← (sigma_strict hc).lt_iff_lt,sigma_zero,sigma_rho hc]
      exact hs
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f' := weight c) (s := Ioi 0) measurableSet_Ioi
    (fun r _ => (sigma_deriv c r).hasDerivWithinAt) (sigma_strict hc).injective.injOn h
  simpa only [hi,abs_of_pos (weight_pos hc _)] using he.symm

theorem transfer (hc : c ∈ Ioo (0:ℝ) 1) : Transfers (density c) (fun _ => 1) (expand c) := by
  intro g hg
  have hd : Continuous (density c) :=
    density_sm.continuous.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (expand c) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((expand_sm hc z).comp z (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  simp only [ENNReal.ofReal_one,one_mul]
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [polar_sq (fun x => ENNReal.ofReal (density c x) * g (expand c x)) (hd.measurable.ennreal_ofReal.mul (hg.comp he.measurable)),polar_sq g hg]
  apply lintegral_congr
  intro t
  refine Eq.trans ?_ (rescale hc (fun s => g (point 0 (√s) t)))
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [density,point_sq (le_of_lt hs),expand_point hc (le_of_lt hs)]

end Shell
end MountainPasses.Ridge
