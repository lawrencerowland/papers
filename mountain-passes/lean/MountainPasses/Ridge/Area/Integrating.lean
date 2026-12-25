import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace MountainPasses
namespace Ridge

/-! Differentiation under an integral on a compact set, also with extra
parameters. We only require smoothness near the points being integrated. -/

variable {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {K : Set G} {U : Set E}
  {f : E × G → F}

def partialLeft (f : E × G → F) (z : E × G) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E G)

omit [FiniteDimensional ℝ E] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem partialLeft_smooth {z : E × G} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (partialLeft f) z :=
  (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

theorem param_hasFDerivAt (hU : IsOpen U) (hK : IsCompact K)
    (h : ∀ x ∈ U, ∀ y ∈ K, ContDiffAt ℝ ∞ f (x,y)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun a => ∫ y in K, f (a,y) ∂μ)
      (∫ y in K, partialLeft f (x,y) ∂μ) x := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hc (a) (ha : a ∈ U) : IntegrableOn (fun y => f (a,y)) K μ :=
    ContinuousOn.integrableOn_compact hK fun y hy =>
      ((h a ha y hy).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hd (a) (ha : a ∈ U) (y) (hy : y ∈ K) :=
    (partialLeft_smooth (h a ha y hy)).continuousAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod hK).exists_bound_of_continuousOn
    (f := partialLeft f) (fun z hz => (hd _ (hs hz.1) _ hz.2).continuousWithinAt)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun a y => f (a,y)) (F' := fun a y => partialLeft f (a,y)) (bound := fun _ => C)
    hr ((hU.eventually_mem hx).mono fun a ha => (hc a ha).aestronglyMeasurable) (hc x hx)
    ?_ ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
  · exact (ContinuousOn.integrableOn_compact (μ := μ) hK (f := fun y => partialLeft f (x,y))
      fun y hy => ((hd x hx y hy).comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with y hy a ha
    exact hC (a,y) ⟨ball_subset_closedBall ha,hy⟩
  · filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with y hy a ha
    exact ((h a (hs (ball_subset_closedBall ha)) y hy).differentiableAt (by simp)).hasFDerivAt.comp
      a (hasFDerivAt_prodMk_left a y)

theorem param_smooth (hU : IsOpen U) (hK : IsCompact K)
    (h : ∀ x ∈ U, ∀ y ∈ K, ContDiffAt ℝ ∞ f (x,y)) :
    ContDiffOn ℝ ∞ (fun a => ∫ y in K, f (a,y) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun a ha => (param_hasFDerivAt hU hK h ha).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun a ha => (param_hasFDerivAt hU hK h ha).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (f := partialLeft f) (fun a ha y hy => partialLeft_smooth (h a ha y hy))).congr
      (fun a ha => (param_hasFDerivAt hU hK h ha).fderiv)

end Ridge
end MountainPasses
