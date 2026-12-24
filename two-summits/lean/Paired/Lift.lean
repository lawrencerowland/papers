import Paired.Choices
/-! §8. Transfer the disc obstruction to the square. Distances scale
by four and areas by sixteen. Cutting off below half the pass gives
a smooth extension by zero without modifying the relevant bands. -/
noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff Gradient
namespace Paired
open Sard MountainPasses

def shrinkSq (x : Plane) : ℂ := (4:ℝ)⁻¹ • Complex.equivRealProdCLM.symm x
def growSq (z : ℂ) : Plane := Complex.equivRealProdCLM ((4:ℝ) • z)

@[simp] theorem restore (p : Plane) : growSq (shrinkSq p) = p := by
  rw [growSq,shrinkSq,smul_inv_smul₀ (by norm_num : (4:ℝ) ≠ 0)]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

@[simp] theorem restore' (p : ℂ) : shrinkSq (growSq p) = p := by
  rw [growSq,shrinkSq,ContinuousLinearEquiv.symm_apply_apply,
    inv_smul_smul₀ (by norm_num : (4:ℝ) ≠ 0)]

theorem shrink_continuous : Continuous shrinkSq :=
  continuous_const.smul Complex.equivRealProdCLM.symm.continuous

theorem grow_smooth : ContDiff ℝ ∞ growSq :=
  Complex.equivRealProdCLM.contDiff.comp (contDiff_const.smul contDiff_id)

theorem shrink_in {x : Plane} (hx : x ∈ frame) : shrinkSq x ∈ inside := by
  rw [inside,mem_ball,dist_zero_right,shrinkSq,norm_smul,Real.norm_eq_abs]
  have h1 : |x.1| ≤ 2 := abs_le.mpr ⟨hx.1.1,hx.2.1⟩
  have h2 : |x.2| ≤ 2 := abs_le.mpr ⟨hx.1.2,hx.2.2⟩
  have ha : ‖Complex.equivRealProdCLM.symm x‖^2 = x.1*x.1+x.2*x.2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    rfl
  norm_num
  nlinarith [sq_abs x.1,sq_abs x.2,abs_nonneg x.1,abs_nonneg x.2]

theorem grow_area {S : Set Plane} (hS : MeasurableSet S) :
    volume (growSq ⁻¹' S) = ENNReal.ofReal (1/16) * volume S := by
  change volume ((fun x : ℂ => (4:ℝ) • x) ⁻¹' (Complex.measurableEquivRealProd ⁻¹' S)) = _
  rw [Measure.addHaar_preimage_smul _ (by norm_num : (4:ℝ) ≠ 0),
    Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet]
  norm_num [Complex.finrank_real_complex]

def trim (s : ℝ) (f : Plane → ℝ) (p : Plane) :=
  frame.indicator (fun z => f z * Real.smoothTransition (4*f z/s-1)) p

def lifted (s : ℝ) (f : Plane → ℝ) (z : ℂ) := trim s f (growSq z)

variable {f : Plane → ℝ} {s : ℝ}

theorem trim_smooth (h : Admissible f) (hs : 0 < s) : ContDiff ℝ ∞ (trim s f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hi : p ∈ Sard.inner
  · have hf := h.smooth
    have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hu : ContDiff ℝ ∞ (fun z => f z * Real.smoothTransition (4*f z/s-1)) := by fun_prop
    apply hu.contDiffAt.congr_of_eventuallyEq
    filter_upwards [inner_open.mem_nhds hi] with x hx
    exact indicator_of_mem (inner_sub hx) _
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  by_cases hp : p ∈ frame
  · have hv : ∀ᶠ z in 𝓝 p, f z < s/4 :=
      h.smooth.continuous.continuousAt.tendsto.eventually
        (gt_mem_nhds (show f p < s/4 by rw [h.rim _ hp hi];positivity))
    filter_upwards [hv] with z hz
    by_cases hh : z ∈ frame
    · rw [trim,indicator_of_mem hh,Real.smoothTransition.zero_of_nonpos
        (show 4*f z/s-1 ≤ 0 by field_simp;linarith),mul_zero]
    exact indicator_of_notMem hh _
  filter_upwards [frame_compact.isClosed.isOpen_compl.mem_nhds hp] with z hz
  exact indicator_of_notMem hz _

theorem lifted_smooth (h : Admissible f) (hs : 0 < s) : ContDiff ℝ ∞ (lifted s f) :=
  (trim_smooth h hs).comp grow_smooth

theorem trim_high (hs : 0 < s) {x : Plane} (hx : x ∈ frame) (hh : s/2 ≤ f x) :
    trim s f x = f x := by
  rw [trim,indicator_of_mem hx, Real.smoothTransition.one_of_one_le
    (show 1 ≤ 4*f x/s-1 by field_simp;linarith),mul_one]

theorem trim_le (h : Admissible f) (s : ℝ) {x : Plane} (hx : x ∈ frame) :
    trim s f x ≤ f x := by
  have hp : 0 ≤ f x := by
    by_cases hi : x ∈ Sard.inner
    · exact (h.pos _ hi).le
    rw [h.rim _ hx hi]
  rw [trim,indicator_of_mem hx]
  exact mul_le_of_le_one_right hp (Real.smoothTransition.le_one _)

theorem lifted_above (h : Admissible f) {z : ℂ} (hz : 0 < lifted s f z) :
    growSq z ∈ frame ∧ lifted s f z ≤ f (growSq z) := by
  have hx : growSq z ∈ frame := by
    by_contra hn
    rw [lifted,trim,indicator_of_notMem hn] at hz
    exact (lt_irrefl _ hz)
  exact ⟨hx,trim_le h s hx⟩

theorem lifted_rim (s : ℝ) (f : Plane → ℝ) {z : ℂ} (hz : z ∈ sphere 0 1) :
    lifted s f z = 0 := by
  unfold lifted trim
  apply indicator_of_notMem
  intro hx
  have hi := shrink_in hx
  rw [restore',inside,mem_ball,mem_sphere.mp hz] at hi
  exact lt_irrefl _ hi

theorem smooth_regular {F : ℂ → ℝ} (h : ContDiff ℝ ∞ F) : Regular id F := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ F) := h.fderiv_right (by simp)
  have hc : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hh.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨C,hC⟩ := disc_compact.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ F)) hc.continuousOn
  refine ⟨h.continuous.continuousOn,(h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffOn,C,?_⟩
  intro x hx y hy _
  rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map,id,dist_eq_norm]
  exact disc_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hh.differentiable (by simp) z) hC (inside_subset hy) (inside_subset hx)

theorem osgood_id : osgood id = ⊤ := by
  by_contra h
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 1) := by
    refine ⟨measurable_inv.aestronglyMeasurable,?_⟩
    refine (hasFiniteIntegral_iff_ofReal ?_).mpr ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
        with x hx using inv_nonneg.mpr hx.1.le
    simpa [osgood,reciprocal,one_div] using lt_top_iff_ne_top.mpr h
  have ha := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr hi
  norm_num [intervalIntegrable_inv_iff,uIcc] at ha

end Paired
