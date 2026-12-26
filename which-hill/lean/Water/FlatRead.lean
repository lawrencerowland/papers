import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.PhaseBands

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! One specified change holds for most settings in the chosen
interval. A further spot can give a constant reply on a large set
even if its location was selected using that exact change. -/

def scarce (D : Set ℝ) (q : ℝ) := D ⊆ zone ∧ MeasurableSet D ∧ volume.real D ≤ q

theorem cleared (hk : 1000000 ≤ k) (ha : a ∈ Ioc (0:ℝ) 8)
    (b : ℝ) (hc : c ∈ Icc (0:ℝ) 1) : scarce (excluded k a b c) (c/10+0.00002) :=
  ⟨inter_subset_left,excluded_meas _ _ _ _,excluded_bound hk ha b hc⟩

theorem baseline_arc (hk : 1000000 ≤ k) : ∃ D, scarce D 0.03602 ∧
    ∀ u ∈ zone, u ∉ D → 1 ≤ |wave k u| := by
  have ha := cleared hk ⟨pi_pos,show π ≤ 8 by linarith [pi_lt_d2]⟩ (0-0.18*π)
    (show 2*(0.18:ℝ) ∈ Icc 0 1 by norm_num)
  refine ⟨_,by convert ha using 1;norm_num,fun u hu hh => ?_⟩
  have he := either_arc (b:=0) (a:=0.18) (by linarith : 0 < k) hu (by norm_num) hh
  rw [sub_zero] at he
  have hg := deep hu
  unfold wave
  rw [abs_mul,abs_of_pos (by linarith : 0 < 2 * Thread.gain u)]
  nlinarith [prior_angle]

theorem small_arc (hk : 1000000 ≤ k) (y : ℝ) : ∃ D, scarce D 0.06002 ∧
    ∀ u ∈ zone, u ∉ D → 1 ≤ |y-wave k u| := by
  have hp : 0 < k := by linarith
  have ha : 2*π ∈ Ioc (0:ℝ) 8 := ⟨by positivity,by linarith [pi_lt_d2]⟩
  have hb : (0.6:ℝ) ∈ Icc 0 1 := by norm_num
  rcases le_or_gt 0.5 y with hl|hl
  · have hw := cleared hk ha (-0.1*π) hb
    refine ⟨_,by convert hw using 1;norm_num,fun u hu hh => ?_⟩
    have he := side_angle.trans_le (low_arc hp hu hh)
    exact le_trans (by unfold wave;nlinarith [deep hu]) (le_abs_self _)
  rcases le_or_gt y (-0.5) with hr|hr
  · have hw := cleared hk ha (-1.1*π) hb
    refine ⟨_,by convert hw using 1;norm_num,fun u hu hh => ?_⟩
    have he := side_angle.trans_le (high_arc hp hu hh)
    exact le_trans (by unfold wave;nlinarith [deep hu]) (neg_le_abs _)
  have hw := cleared hk ⟨pi_pos,show π ≤ 8 by linarith [pi_lt_d2]⟩ (0-0.3*π)
    (show 2*(0.3:ℝ) ∈ Icc 0 1 by norm_num)
  refine ⟨_,by convert hw using 1;norm_num,fun u hu hh => ?_⟩
  have he := either_arc (b:=0) (a:=0.3) hp hu (by norm_num) hh
  rw [sub_zero] at he
  have hg := deep hu
  have hw' : 1.5 ≤ |wave k u| := by
    rw [wave,abs_mul,abs_of_pos (by linarith : 0 < 2*Thread.gain u)]
    nlinarith [middle_angle]
  have hy : |y| ≤ 0.5 := abs_le.mpr ⟨hr.le,hl.le⟩
  rw [abs_sub_comm]
  exact le_trans (by linarith) (abs_sub_abs_le_abs_sub _ _)

theorem last_arc (hk : 1000000 ≤ k) : ∃ D, scarce D 0.00202 ∧
    ∀ u ∈ zone, u ∉ D → 0.02 < |cos (k*u)| := by
  have ha := cleared hk ⟨pi_pos,show π ≤ 8 by linarith [pi_lt_d2]⟩ (π/2-0.01*π)
    (show 2*(0.01:ℝ) ∈ Icc 0 1 by norm_num)
  refine ⟨_,by convert ha using 1;norm_num,fun u hu hh => ?_⟩
  have he := either_arc (b:=π/2) (a:=0.01) (by linarith : 0 < k) hu (by norm_num) hh
  rw [sin_sub_pi_div_two,abs_neg] at he
  exact last_angle.trans_le he

end Survey
end Water.Track
