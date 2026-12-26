import Water.Foothold

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open LogRidge (swing invSq slow swing_rate slow_rate unit_inv swing_bound)
open Metric

abbrev Gears := ℝ × Plane × Plane
def gears (y : ℝ) : Gears := (√y,pick y,invSq (slow y),cos (phase y))
def velocity (w : Gears) : Plane :=
  (-(w.2.2.1 - 2*w.2.1.1^2)*w.1,-w.2.2.2/2)
def speed (u : ℝ) (w : Gears) := fderiv ℝ (readOff u) w.2.1 (velocity w)

theorem gear_bounds (hy : y ≤ 1) : gears y ∈ closedBall (0:Gears) 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,
    Prod.norm_def,Prod.norm_def]
  exact max_le ((abs_of_nonneg (sqrt_nonneg y)).trans_le (sqrt_le_one.mpr hy))
    (max_le (max_le ((swing_bound _).trans (by norm_num)) (abs_sin_le_one _))
      (max_le ((abs_of_pos (unit_inv _).1).trans_le (unit_inv _).2) (abs_cos_le_one _)))

theorem pick_rate (hy : 0 < y) :
    HasDerivAt pick ((√y/y^2) • velocity (gears y)) y := by
  have h := (swing_rate _).comp y (slow_rate hy.ne')
  convert h.prodMk (phase_rate hy.ne').sin using 1
  ext <;> simp [velocity,gears,pick] <;> field_simp
  rw [sq_sqrt hy.le]
  ring

theorem sample_rate (u : ℝ) (hy : 0 < y) :
    HasDerivAt (sample u) ((√y/y^2)*speed u (gears y)) y := by
  have hh := ((readOff_smooth u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
    (pick_rate hy)
  rw [map_smul,smul_eq_mul] at hh
  exact hh

theorem speed_bound (u : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Ioc (0:ℝ) 1, -C*√y ≤ y^2*deriv (sample u) y := by
  have hc : Continuous (speed u) := by
    have he := (readOff_smooth u).continuous_fderiv (by simp)
    exact (he.comp (show Continuous (fun w : Gears => w.2.1) by fun_prop)).clm_apply
      (show Continuous velocity by unfold velocity;fun_prop)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Gears) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun y hy => ?_⟩
  have h := hC _ (gear_bounds hy.2)
  rw [Real.norm_eq_abs] at h
  rw [(sample_rate u hy.1).deriv,← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero 2 hy.1.ne'),mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_le.mp h).1 (sqrt_nonneg _)

theorem reserve (u : ℝ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), 1 ≤ sample u y/(4*y^2) + deriv (sample u) y := by
  obtain ⟨C,hC⟩ := speed_bound u
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,ample u (4*(C+1))] with y h hW
  have hp := h.1
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have hs := hC y ⟨h.1,h.2.le⟩
  have hy : y ≤ √y := by nlinarith [sq_sqrt h.1.le,sqrt_le_one.mpr h.2.le,sqrt_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_right h.2.le hp.le]

end Water.RootRidge
