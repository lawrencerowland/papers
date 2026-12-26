import Paired.Inverse

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Scan
open Paired Paired.Sard Paired.Layout

/-! Chord measurements in the square. We parametrise a line by y.
For each slope p this differs from arclength only by the known constant
√(1+p²). Whole-plane integrals use Lebesgue measure. -/

def point (p b y : ℝ) : Plane := (b-p*y,y)
def sectionAt (p b : ℝ) := point p b ⁻¹' frame
def total (f : Plane → ℝ) (p b : ℝ) := ∫ y in sectionAt p b, f (point p b y)
def traceLaw (f : Plane → ℝ) (p b : ℝ) :=
  (volume.restrict (sectionAt p b)).map (f ∘ point p b)

def shear (p : ℝ) : Plane ≃ₜ Plane where
  toFun z := (z.1-p*z.2,z.2)
  invFun z := (z.1+p*z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {p b : ℝ} {f g : Plane → ℝ}

theorem point_cont (p b : ℝ) : Continuous (point p b) := by
  unfold point;fun_prop

theorem section_meas (p b : ℝ) : MeasurableSet (sectionAt p b) :=
  frame_compact.isClosed.measurableSet.preimage (point_cont p b).measurable

theorem section_compact (p b : ℝ) : IsCompact (sectionAt p b) := by
  apply isCompact_Icc.of_isClosed_subset (s := strip)
    (frame_compact.isClosed.preimage (point_cont p b))
  intro y hy
  have hm : point p b y ∈ frame := hy
  exact ⟨hm.1.2,hm.2.2⟩

theorem from_law (hf : Continuous f) (hg : Continuous g)
    (he : traceLaw f p b = traceLaw g p b) : total f p b = total g p b := by
  have h := congrArg (fun μ : Measure ℝ => ∫ t : ℝ, t ∂μ) he
  dsimp only [traceLaw] at h
  rw [integral_map (hf.comp (point_cont p b)).aemeasurable (show AEStronglyMeasurable (fun t : ℝ => t) _ from measurable_id.aestronglyMeasurable),
    integral_map (hg.comp (point_cont p b)).aemeasurable (show AEStronglyMeasurable (fun t : ℝ => t) _ from measurable_id.aestronglyMeasurable)] at h
  exact h

theorem frame_integrable (hf : Continuous f) :
    Integrable (frame.indicator f) (volume.prod volume) := by
  rw [integrable_indicator_iff frame_compact.isClosed.measurableSet]
  exact hf.continuousOn.integrableOn_compact frame_compact

theorem shear_integrable (hf : Continuous f) (p : ℝ) :
    Integrable (fun z : Plane => frame.indicator f (shear p z)) (volume.prod volume) := by
  have he : (fun z : Plane => frame.indicator f (shear p z)) =
      ((shear p) ⁻¹' frame).indicator (f ∘ shear p) := by
    ext z
    rfl
  have hc := (shear p).isCompact_preimage.mpr frame_compact
  rw [he,integrable_indicator_iff hc.isClosed.measurableSet]
  exact (hf.comp (shear p).continuous).continuousOn.integrableOn_compact hc

theorem shear_integral (hf : Continuous f) (p : ℝ) :
    ∫ z in frame, f z = ∫ b : ℝ, ∫ y : ℝ, frame.indicator f (point p b y) := by
  rw [← integral_indicator frame_compact.isClosed.measurableSet,Measure.volume_eq_prod,
    integral_prod_symm _ (frame_integrable hf)]
  have hi := integral_prod _ (shear_integrable hf p)
  have hj := integral_prod_symm _ (shear_integrable hf p)
  refine Eq.trans ?_ (hj.symm.trans hi)
  apply integral_congr_ae
  filter_upwards with y
  have hh := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => frame.indicator f (x,y)) (-(p*y))
  exact hh.symm

def projected (f : Plane → ℝ) (n : ℕ) (p : ℝ) :=
  ∫ z in frame, (p*z.2 + z.1)^n * f z

theorem moment (hf : Continuous f) (n : ℕ) (p : ℝ) :
    projected f n p = ∫ b : ℝ, b^n * total f p b := by
  rw [projected,shear_integral (by fun_prop) p]
  apply integral_congr_ae
  filter_upwards with b
  rw [total,← integral_const_mul,← integral_indicator (section_meas p b)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : point p b y ∈ frame
  · rw [indicator_of_mem h,indicator_of_mem (show y ∈ sectionAt p b from h)]
    simp [point]
  rw [indicator_of_notMem h,indicator_of_notMem (show y ∉ sectionAt p b from h)]

end Water.Scan
