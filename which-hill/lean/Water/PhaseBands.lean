import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.Stripes

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Away from the excluded arcs a reading can be made identically
bare. Only elementary inequalities are needed at the arc endpoints. -/

theorem between_arcs (ha : 0 ≤ a) (hx : x ∈ Icc a (π-a)) : sin a ≤ sin x := by
  rcases le_or_gt x (π/2) with h|h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hx.1
  rw [← sin_pi_sub x]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
    (by linarith [hx.2])

theorem either_arc (hk : 0 < k) (hu : u ∈ zone) (ha : 0 ≤ a)
    (hh : u ∉ excluded k π (b-a*π) (2*a)) :
    sin (a*π) ≤ |sin (k*u-b)| := by
  obtain ⟨n,z,hz,he⟩ := safe_remainder hk pi_pos hu hh
  have hw : z-a*π ∈ Icc (a*π) (π-a*π) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  rw [show k*u-b = z-a*π+n*π by linarith,sin_add_int_mul_pi,abs_mul]
  have hn : |(-1:ℝ)^n| = 1 := by rw [← Real.norm_eq_abs,norm_zpow];simp
  rw [hn,one_mul]
  exact (between_arcs (by positivity) hw).trans (le_abs_self _)

theorem high_arc (hk : 0 < k) (hu : u ∈ zone)
    (hh : u ∉ excluded k (2*π) (-1.1*π) 0.6) :
    sin (0.1*π) ≤ sin (k*u) := by
  obtain ⟨n,z,hz,he⟩ := safe_remainder hk (by positivity : 0 < 2*π) hu hh
  rw [he,sin_add_int_mul_two_pi]
  exact between_arcs (by positivity) ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem low_arc (hk : 0 < k) (hu : u ∈ zone)
    (hh : u ∉ excluded k (2*π) (-0.1*π) 0.6) :
    sin (0.1*π) ≤ -sin (k*u) := by
  obtain ⟨n,z,hz,he⟩ := safe_remainder hk (by positivity : 0 < 2*π) hu hh
  rw [he,sin_add_int_mul_two_pi,← sin_sub_pi]
  exact between_arcs (by positivity) ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem small_sine (hx : x ∈ Icc a b) (ha : 0 < a) (hb : b ≤ 1) :
    a-b^3/4 < sin x := by
  have h0 := ha.trans_le hx.1
  have h₁ := sin_gt_sub_cube h0 (hx.2.trans hb)
  linarith [pow_le_pow_left₀ h0.le hx.2 3,hx.1]

theorem prior_angle : 0.51 < sin (0.18*π) := by
  have h := small_sine
    (show 0.18*π ∈ Icc (0.565:ℝ) 0.57 from ⟨by linarith [pi_gt_d2],by linarith [pi_lt_d2]⟩)
    (by norm_num) (by norm_num)
  linarith

theorem middle_angle : 0.79 < sin (0.3*π) := by
  rw [← cos_pi_div_two_sub,show π/2-0.3*π = 0.2*π by ring]
  nlinarith [one_sub_sq_div_two_le_cos (x:=0.2*π),pi_lt_d2,pi_pos]

theorem side_angle : 0.29 < sin (0.1*π) := by
  have h := small_sine
    (show 0.1*π ∈ Icc (0.31:ℝ) 0.32 from ⟨by linarith [pi_gt_d2],by linarith [pi_lt_d2]⟩)
    (by norm_num) (by norm_num)
  linarith

theorem last_angle : 0.02 < sin (0.01*π) := by
  have h := small_sine
    (show 0.01*π ∈ Icc (0.03:ℝ) 0.04 from ⟨by linarith [pi_gt_d2],by linarith [pi_lt_d2]⟩)
    (by norm_num) (by norm_num)
  linarith

theorem zone_dial (hu : u ∈ zone) : u ∈ Icc (99:ℝ) 100 := ⟨by linarith [hu.1],hu.2⟩

theorem deep (hu : u ∈ zone) : 0.99 < Thread.gain u := by
  have hf : (1:ℝ) / 100 > exp (-8) := by
    rw [exp_neg,gt_iff_lt,inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht 8
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have hh := gain_odds (show (0.9:ℝ) ∈ Ioo 0 1 by norm_num)
  have hz := exp_lt_exp.mpr (show (0.9:ℝ)⁻¹ - (1-0.9)⁻¹ < -8 by norm_num)
  have he := mul_le_mul_of_nonneg_left (hz.trans hf).le (smoothTransition.nonneg 0.9)
  have hl : 0.99 < Thread.gain 99.9 := by
    rw [Thread.gain,show (99.9:ℝ)-99=0.9 by norm_num]
    linarith
  exact hl.trans_le (scaling.monotoneOn ⟨by norm_num,by norm_num⟩ (zone_dial hu) hu.1)

end Survey
end Water.Track
