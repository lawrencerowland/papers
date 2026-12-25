import MountainPasses.Ridge.Weights.CapArea
import MountainPasses.Ridge.Saddle.LocalDensity

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

namespace Sector

variable {f : ℝ → ℝ} {t s : ℝ} {z : ℂ}

def fade (r : ℝ) := smoothTransition (2*r-1)
def veil (z : ℂ) := 1-fade ‖z‖
def radii := Icc (1/2:ℝ) 1

theorem fade_sm : ContDiff ℝ ∞ fade :=
  smoothTransition.contDiff.comp (f := fun r => 2*r-1) (by fun_prop)

theorem fade_der : Continuous (deriv fade) :=
  (fade_sm.of_le (by simp : (∞ : WithTop ℕ∞)+1 ≤ (∞ : WithTop ℕ∞))).deriv' |>.continuous

theorem fade_mono : Monotone fade := fun _ _ h => smoothTransition.monotone (by linarith)
theorem fade_lo (ht : t ≤ 1/2) : fade t = 0 := smoothTransition.zero_of_nonpos (by linarith)
theorem fade_hi (ht : 1 ≤ t) : fade t = 1 := smoothTransition.one_of_one_le (by linarith)

theorem veil_sm : ContDiff ℝ ∞ veil := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2)] with z hz
    rw [veil,fade_lo (le_of_lt (by simpa using hz)),sub_zero]
  exact contDiffAt_const.sub (fade_sm.contDiffAt.comp (f := fun z => ‖z‖) z
    (contDiffAt_id.norm ℝ hz))

theorem veil_nn (z : ℂ) : 0 ≤ veil z := sub_nonneg.mpr (smoothTransition.le_one _)
theorem veil_one : veil 0 = 1 := by rw [veil,norm_zero,fade_lo (by norm_num),sub_zero]
theorem veil_off (hz : 1 ≤ ‖z‖) : veil z = 0 := by rw [veil,fade_hi hz,sub_self]
theorem veil_even (z : ℂ) : veil (-z) = veil z := by rw [veil,norm_neg,veil]

theorem veil_layers (z : ℂ) :
    ENNReal.ofReal (veil z) = ∫⁻ r in radii,
      (Ici ‖z‖).indicator (fun r => ENNReal.ofReal (deriv fade r)) r := by
  rw [radii,setLIntegral_indicator measurableSet_Ici,show Ici ‖z‖ ∩ Icc (1/2:ℝ) 1 = Icc (max ‖z‖ (1/2)) 1 by
    ext x; simp only [mem_inter_iff,mem_Ici,mem_Icc,max_le_iff,and_assoc]]
  by_cases hh : 1 < ‖z‖
  · rw [Icc_eq_empty_of_lt (lt_max_of_lt_left hh),veil_off hh.le]
    simp
  let a := max ‖z‖ (1/2)
  have ha : a ≤ 1 := max_le (le_of_not_gt hh) (by norm_num)
  have h0 : 0 ≤ᶠ[ae (volume.restrict (Ioc a 1))] deriv fade :=
    Eventually.of_forall fun _ => fade_mono.deriv_nonneg
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (fade_der.integrableOn_Icc.mono_set Ioc_subset_Icc_self) h0,
    ← intervalIntegral.integral_of_le ha,intervalIntegral.integral_deriv_eq_sub
      (fun _ _ => fade_sm.differentiable (by simp) _) (fade_der.intervalIntegrable _ _),
    fade_hi le_rfl,veil]
  rcases le_total ‖z‖ (1/2) with ht|ht
  · simp only [a,max_eq_right ht,fade_lo ht,fade_lo le_rfl]
  simp [a,max_eq_left ht]

theorem veil_integral (u : ℂ → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ z, ENNReal.ofReal (veil z) * u z) =
      ∫⁻ r in radii, ENNReal.ofReal (deriv fade r) *
        ∫⁻ z in closedBall (0:ℂ) r, u z := by
  let M := fun z : ℂ => fun r : ℝ =>
    (Ici ‖z‖).indicator (fun r => ENNReal.ofReal (deriv fade r)) r * u z
  have hm : Measurable (Function.uncurry M) := by
    let s := {x : ℂ × ℝ | ‖x.1‖ ≤ x.2}
    have hs : MeasurableSet s := measurableSet_le measurable_fst.norm measurable_snd
    have he : Function.uncurry M = fun x : ℂ × ℝ =>
        s.indicator (fun p => ENNReal.ofReal (deriv fade p.2)) x * u x.1 := by
      funext x
      simp only [M,Function.uncurry,indicator,s,mem_setOf_eq,mem_Ici]
    rw [he]
    exact ((fade_der.measurable.comp measurable_snd).ennreal_ofReal.indicator hs).mul
      (hu.comp measurable_fst)
  calc
    _ = ∫⁻ z, ∫⁻ r in radii, M z r := by
      apply lintegral_congr
      intro z
      rw [veil_layers]
      exact (lintegral_mul_const _ (fade_der.measurable.ennreal_ofReal.indicator measurableSet_Ici)).symm
    _ = ∫⁻ r in radii, ∫⁻ z, M z r := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro r
      rw [← lintegral_indicator measurableSet_closedBall,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro z
      by_cases hz : ‖z‖ ≤ r <;> simp [M,indicator,mem_closedBall,hz]

end Sector
end MountainPasses.Ridge
