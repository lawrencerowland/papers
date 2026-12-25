import MountainPasses.Ridge.Saddle.Ray

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {d s c : ℝ} {z : ℂ}

open scoped ComplexConjugate

theorem S_even (f : ℝ → ℝ) (z : ℂ) : S f (-z) = S f z := by
  simp [S,direction,quad]

theorem terrain_conj (f : ℝ → ℝ) (c : ℝ) (z : ℂ) : terrain f c (conj z) = terrain f c z := by
  simp [terrain,quad,S,direction]

theorem terrain_near (f : ℝ → ℝ) (c : ℝ) :
    terrain f c =ᶠ[𝓝 0] fun z => c*S f z := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  exact terrain_lo (le_of_lt (by simpa using hz))

theorem terrain_origin {w : ℝ → ℝ} (hw : Modulus w) (hf : osgood w ≠ ⊤) (c : ℝ) :
    HasFDerivAt (terrain (U w) c) (0 : ℂ →L[ℝ] ℝ) 0 := by
  apply HasFDerivAt.congr_of_eventuallyEq _ (terrain_near _ _)
  simpa only [smul_zero,Pi.smul_def,smul_eq_mul] using (S_origin hw hf).const_smul c

variable (H : Fits f c)
include H

theorem radial_regular (hz : z ≠ 0) (hd : quad z ≠ 0) :
    fderiv ℝ (terrain f c) z z ≠ 0 := by
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hn : direction z ≠ 0 := div_ne_zero hd hs.ne'
  obtain ⟨hdiff,hp⟩ := patch_deriv H (direction z) hs
  have hq : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const z
  have hu : HasFDerivAt (terrain f c) (fderiv ℝ (terrain f c) z) ((1:ℝ) • z) := by
    rw [one_smul]
    exact (Jet.d (terrain_sm H.scale c hz)).hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => t^2*‖z‖^2) (2*‖z‖^2) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (‖z‖^2)
  have ha : HasDerivAt (patch f c (direction z))
      (deriv (patch f c (direction z)) (‖z‖^2)) ((1:ℝ)^2*‖z‖^2) := by
    simpa using hdiff.hasDerivAt
  have he : terrain f c ∘ (fun t : ℝ => t • z) =ᶠ[𝓝 1]
      fun t => patch f c (direction z) (t^2*‖z‖^2) * direction z := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with t ht
    rw [Function.comp_apply,terrain_eq,direction_smul ht,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hj := ((ha.comp 1 hr).mul_const (direction z)).congr_of_eventuallyEq he
  rw [(hu.comp_hasDerivAt 1 hq).unique hj]
  exact mul_ne_zero (mul_ne_zero hp.ne' (by positivity)) hn

theorem diagonal_regular (hz : z ≠ 0) (hd : quad z = 0) :
    fderiv ℝ (terrain f c) z 1 ≠ 0 := by
  have hn : z.re ≠ 0 := by
    intro h
    apply hz
    rw [Complex.ext_iff]
    simp only [Complex.zero_re,Complex.zero_im,h,true_and]
    unfold quad at hd
    nlinarith
  have hv : HasDerivAt (fun t : ℝ => z + (t:ℂ)) 1 0 := by
    have ha : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    exact ha.const_add z
  have hg : HasFDerivAt (terrain f c) (fderiv ℝ (terrain f c) z) (z+((0:ℝ):ℂ)) := by
    simpa using (Jet.d (terrain_sm H.scale c hz)).hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => terrain f c (z+(t:ℂ))) (ratio f c z * (2*z.re)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Tendsto (fun t : ℝ => ratio f c (z+(t:ℂ))*(2*z.re+t))
        (𝓝 0) (𝓝 (ratio f c z * (2*z.re))) := by
      have hq : ContinuousAt (fun t : ℝ => ratio f c (z+(t:ℂ))) 0 :=
        (show ContinuousAt (ratio f c) (z+((0:ℝ):ℂ)) by simpa using ratio_cont H hz).comp
          (f := fun t : ℝ => z+(t:ℂ)) hv.continuousAt
      simpa using (hq.mul (show ContinuousAt (fun t : ℝ => 2*z.re+t) 0 by fun_prop)).tendsto
    apply (tendsto_nhdsWithin_of_tendsto_nhds hc).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have he : quad (z+(t:ℂ)) = t*(2*z.re+t) := by
      simp only [quad,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
      unfold quad at hd
      linarith
    simp only [zero_add,Complex.ofReal_zero,add_zero,← ratio_mul,hd,he,mul_zero,sub_zero,
      smul_eq_mul]
    field_simp
  rw [(hg.comp_hasDerivAt (l := terrain f c) (l' := fderiv ℝ (terrain f c) z) 0 hv).unique hr]
  exact mul_ne_zero (ratio_pos H hz).ne' (mul_ne_zero two_ne_zero hn)

theorem terrain_regular (hz : z ≠ 0) : fderiv ℝ (terrain f c) z ≠ 0 := by
  intro he
  by_cases hd : quad z = 0
  · exact diagonal_regular H hz hd (by rw [he]; rfl)
  exact radial_regular H hz hd (by rw [he];rfl)

theorem terrain_vertical (hz : z ≠ 0) (hx : z.re = 0) :
    fderiv ℝ (terrain f c) z Complex.I ≠ 0 := by
  have hn : z.im ≠ 0 := fun h => hz (Complex.ext hx h)
  have hd : quad z ≠ 0 := by simp [quad,hx,hn]
  have he : z.im • Complex.I = z := by apply Complex.ext <;> simp [hx]
  intro h
  apply radial_regular H hz hd
  calc
    _ = fderiv ℝ (terrain f c) z (z.im • Complex.I) := by rw [he]
    _ = 0 := by rw [map_smul,h,smul_zero]

end MountainPasses.Ridge.Sector
