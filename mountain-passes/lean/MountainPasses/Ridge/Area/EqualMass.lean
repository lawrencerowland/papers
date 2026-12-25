import MountainPasses.Ridge.Area.Plane

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal Real
namespace MountainPasses.Ridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {w v : E → ℂ → ℝ} {a c : E → ℝ} {p : E}

def half := Icc (-(1/2):ℝ) (1/2)
def square : Set XY := half ×ˢ half

theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem hasExterior {u : XY} (hu : u ∉ square) : exterior u := by
  unfold exterior
  by_contra! hn
  exact hu ⟨abs_le.mp hn.1.le,abs_le.mp hn.2.le⟩

theorem box_in {u : XY} (hu : u ∈ square) : xy.symm u ∈ disc := by
  simp only [disc,mem_closedBall,dist_zero_right]
  have hl : ‖xy.symm u‖^2 ≤ 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change u.1*u.1+u.2*u.2 ≤ 1
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hu
    nlinarith
  nlinarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem box_eq (g : E → XY → ℝ) (hc : Continuous (g p)) :
    boxMass g p = ∫ z in square, g p z := by
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) square_compact
  have hh (f : ℝ → ℝ) : mean f = ∫ x in half, f x := by
    rw [mean,intervalIntegral.integral_of_le (by norm_num),half,integral_Icc_eq_integral_Ioc]
  change _ = ∫ z in half ×ˢ half, g p z ∂(volume.prod volume)
  rw [setIntegral_prod _ hi, boxMass, hh]
  exact integral_congr_ae (Eventually.of_forall fun x => hh (col g (p,x)))

omit [FiniteDimensional ℝ E] in
theorem equal_mass (hw : BoxWeight U a c (rect w)) (hv : BoxWeight U a c (rect v))
    (hp : p ∈ U) (hm : (∫ z in disc, w p z) = ∫ z in disc, v p z) :
    boxMass (rect w) p = boxMass (rect v) p := by
  have hwc := (hw.smooth.slice hp).continuous
  have hvc := (hv.smooth.slice hp).continuous
  have he : (∫ z in disc, w p z - v p z) =
      ∫ u in square, rect w p u - rect v p u := by
    rw [← integral_indicator disc_closed.measurableSet,← integral_indicator square_compact.measurableSet,
      ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    change disc.indicator _ (xy.symm u) = _
    by_cases hu : u ∈ square
    · rw [indicator_of_mem (box_in hu),indicator_of_mem hu]
      rfl
    rw [indicator_of_notMem hu]
    by_cases hd : xy.symm u ∈ disc
    · rw [indicator_of_mem hd]
      exact sub_eq_zero.mpr ((hw.edge p hp u (hasExterior hu)).trans
        (hv.edge p hp u (hasExterior hu)).symm)
    exact indicator_of_notMem hd _
  have hcw : Continuous (w p) := by
    simpa only [Function.comp_def,rect,ContinuousLinearEquiv.symm_apply_apply] using
      hwc.comp xy.continuous
  have hcv : Continuous (v p) := by
    simpa only [Function.comp_def,rect,ContinuousLinearEquiv.symm_apply_apply] using
      hvc.comp xy.continuous
  rw [integral_sub (hcw.continuousOn.integrableOn_compact disc_compact)
    (hcv.continuousOn.integrableOn_compact disc_compact),hm,sub_self,
    integral_sub (hwc.continuousOn.integrableOn_compact square_compact)
      (hvc.continuousOn.integrableOn_compact square_compact)] at he
  rw [box_eq _ hwc,box_eq _ hvc]
  exact sub_eq_zero.mp he.symm

end MountainPasses.Ridge
