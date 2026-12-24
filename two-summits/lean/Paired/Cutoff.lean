import Paired.Rearrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! A smooth step, flat near both ends and with speed strictly below 5/4. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ContDiff
namespace Paired.Third

def cut (u : ℝ) := smoothTransition (25*u-1)*smoothTransition (25*(1-u)-1)
def area (y : ℝ) := ∫ u in (1/25:ℝ)..y, cut u
def Z := area (24/25)
def D (u : ℝ) := area u / Z

variable {u : ℝ}

theorem cut_smooth : ContDiff ℝ ∞ cut := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold cut
  fun_prop

theorem cut_nonneg (u : ℝ) : 0 ≤ cut u :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
theorem cut_le (u : ℝ) : cut u ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem cut_flat (hu : u ∈ Icc (2/25:ℝ) (23/25)) : cut u = 1 := by
  rw [cut,smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 25*u-1),
    smoothTransition.one_of_one_le (by linarith [hu.2] : 1 ≤ 25*(1-u)-1),mul_one]

theorem Z_bound : 21/25 ≤ Z := by
  have he : (∫ u in (2/25:ℝ)..23/25, cut u) = 21/25 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
      rw [uIcc_of_le (by norm_num : (2:ℝ)/25 ≤ 23/25)]
      exact fun _ h => cut_flat h),intervalIntegral.integral_const]
    norm_num
  rw [← he]
  exact intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall cut_nonneg) (cut_smooth.continuous.intervalIntegrable _ _)

theorem Z_pos : 0 < Z := by linarith [Z_bound]

theorem area_deriv (u : ℝ) : HasDerivAt area (cut u) u :=
  intervalIntegral.integral_hasDerivAt_right (cut_smooth.continuous.intervalIntegrable _ _)
    (cut_smooth.continuous.stronglyMeasurableAtFilter _ _) cut_smooth.continuous.continuousAt

theorem D_smooth : ContDiff ℝ ∞ D := by
  have ha : ContDiff ℝ ∞ area := by
    rw [contDiff_infty_iff_deriv,show deriv area = cut from funext (fun u => (area_deriv u).deriv)]
    exact ⟨fun u => (area_deriv u).differentiableAt,cut_smooth⟩
  exact ha.div_const Z

theorem D_speed (u : ℝ) : deriv D u ∈ Ico (0:ℝ) (5/4) := by
  have he : deriv D u = cut u / Z := ((area_deriv u).div_const Z).deriv
  rw [he]
  exact ⟨div_nonneg (cut_nonneg _) Z_pos.le,(div_lt_iff₀ Z_pos).mpr
    (by linarith [Z_bound,cut_le u])⟩

theorem D_mono : Monotone D :=
  monotone_of_deriv_nonneg (D_smooth.differentiable (by simp)) fun u => (D_speed u).1

theorem D_zero (hu : u ≤ 1/25) : D u = 0 := by
  unfold D area
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
    rw [uIcc_of_ge hu]
    intro x hx
    rw [cut,smoothTransition.zero_of_nonpos (by linarith [hx.2] : 25*x-1 ≤ 0),zero_mul])]
  simp

theorem D_one (hu : 24/25 ≤ u) : D u = 1 := by
  have he : area u = Z := by
    unfold area
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cut_smooth.continuous.intervalIntegrable (1/25) (24/25))
      (cut_smooth.continuous.intervalIntegrable (24/25) u),
      intervalIntegral.integral_congr (a := 24/25) (b := u) (g := fun _ => (0:ℝ)) (by
        rw [uIcc_of_le hu]
        intro x hx
        rw [cut,smoothTransition.zero_of_nonpos (by linarith [hx.1] : 25*(1-x)-1 ≤ 0),mul_zero])]
    simp [Z,area]
  rw [D,he,div_self Z_pos.ne']

end Paired.Third
