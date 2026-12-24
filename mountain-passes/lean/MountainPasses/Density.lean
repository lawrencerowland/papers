import MountainPasses.Pass
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal

namespace MountainPasses

/-! Finite symmetric density almost everywhere for an arbitrary finite Borel measure,
including measures with atoms. Besicovitch differentiation is for closed balls.
We squeeze the *open* intervals in the paper between radii ε(1−ε) and ε. -/

def density (μ : Measure ℝ) (s ε : ℝ) : ℝ := μ.real (ball s ε) / (2 * ε)

theorem density_interval (μ : Measure ℝ) (s ε : ℝ) :
    density μ s ε = μ.real (Ioo (s - ε) (s + ε)) / (2 * ε) := by
  rw [density, Real.ball_eq_Ioo]

def exceptional (μ : Measure ℝ) := {s | Tendsto (density μ s) (𝓝[>] 0) atTop}

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

private def closedDensity (s ε : ℝ) := μ.real (closedBall s ε) / (2 * ε)

private theorem closed_density_ae :
    ∀ᵐ s ∂volume, Tendsto (closedDensity μ s) (𝓝[>] 0) (𝓝 (μ.rnDeriv volume s).toReal) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume, μ.rnDeriv_ne_top volume]
    with s hs hfin
  apply ((ENNReal.tendsto_toReal hfin).comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [Function.comp_apply, ENNReal.toReal_div, Real.volume_closedBall,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * ε by positivity), closedDensity, Measure.real]

private theorem shrink :
    Tendsto (fun ε : ℝ => ε * (1 - ε)) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show Continuous (fun ε : ℝ => ε * (1 - ε)) from
      continuous_id.mul (continuous_const.sub continuous_id)).tendsto' 0 0 (by simp)
      |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    exact mul_pos hε.1 (sub_pos.mpr hε.2)

theorem density_ae :
    ∀ᵐ s ∂volume, Tendsto (density μ s) (𝓝[>] 0) (𝓝 (μ.rnDeriv volume s).toReal) := by
  filter_upwards [closed_density_ae μ] with s hs
  have hlim : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) :=
    ((continuous_const.sub continuous_id).tendsto' 0 (1:ℝ) (by simp)).mono_left
      nhdsWithin_le_nhds
  have hlo := (hs.comp shrink).mul hlim
  rw [mul_one] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hs ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    have hp := hε.1
    have hq := sub_pos.mpr hε.2
    have hlt : ε * (1 - ε) < ε := mul_lt_of_lt_one_right hp (sub_lt_self 1 hp)
    simp only [Function.comp_apply, closedDensity, density]
    rw [← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ hq.ne']
    exact div_le_div_of_nonneg_right (measureReal_mono (closedBall_subset_ball hlt))
      (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    exact div_le_div_of_nonneg_right (measureReal_mono ball_subset_closedBall)
      (show 0 ≤ 2 * ε by positivity)

theorem exceptional_null : volume (exceptional μ) = 0 := by
  have ha : ∀ᵐ s ∂volume, ¬ Tendsto (density μ s) (𝓝[>] 0) atTop :=
    (density_ae μ).mono fun _ hs => not_tendsto_atTop_of_tendsto_nhds hs
  simpa only [ae_iff, not_not, exceptional] using ha

end MountainPasses
