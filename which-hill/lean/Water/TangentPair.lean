import Water.NearGrid

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Two signed measurements. The addition formula first bounds both
cosine coordinates relative to the common sine coordinate. -/

theorem right_angle (hu : u ∈ Icc (99:ℝ) 100) (hv : v ∈ Icc (99:ℝ) 100)
    (he : u < v) (hh : d ∈ Ioo (0:ℝ) (1/10000))
    (hx : wave k u = wave k v) (hy : wave (k+d) u = wave (k+d) v) :
    |across k u| < |across k v| ∧ |across k v| ≤ |wave k u| * (200*d) := by
  have ht : |across k u| < |across k v| := by
    have h₂ := circle_wave k v
    rw [← hx] at h₂
    nlinarith [circle_wave k u,(Thread.gain_bound u).1,scaling hu hv he,
      abs_nonneg (across k v),sq_abs (across k u),sq_abs (across k v)]
  have hs := sin_pos_of_pos_of_lt_pi
    (show 0 < d*u from mul_pos hh.1 (by linarith [hu.1]))
    (by nlinarith [hu.2,hh.1,hh.2,half_turn])
  obtain ⟨ha,hb⟩ := close_angles hu hv he hh
  have hc : 0 < sin (d*v) := by linarith
  rw [wave_add,wave_add,← hx] at hy
  have hq : across k v * sin (d*v) - across k u * sin (d*u) =
      -(wave k u)*(cos (d*v)-cos (d*u)) := by linarith
  have hz := abs_sub_abs_le_abs_sub (across k v * sin (d*v)) (across k u * sin (d*u))
  rw [hq,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hc,abs_of_pos hs] at hz
  refine ⟨ht,le_of_mul_le_mul_right ?_ ha⟩
  linarith [mul_lt_mul_of_pos_right ht hs,mul_le_mul_of_nonneg_left hb (abs_nonneg (wave k u))]

theorem half_sine (ht : t ∈ Ioc (0:ℝ) 1) : t/2 ≤ sin t := by
  have h : 2/π ≥ (1:ℝ)/2 := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have hs := mul_le_sin ht.1.le (by linarith [ht.2,half_turn])
  linarith [mul_le_mul_of_nonneg_right h ht.1.le]

theorem difference_bound (hu : u ∈ Icc (99:ℝ) 100) (hv : v ∈ Icc (99:ℝ) 100)
    (he : u < v) (hh : d ∈ Ioo (0:ℝ) (1/10000))
    (hx : wave k u = wave k v) (hy : wave (k+d) u = wave (k+d) v)
    (hd : |across k u| ≤ |wave k u| * (200*d)) :
    |across k v - across k u| ≤ |wave k u| * (400*d)*(v-u) := by
  have hp := hh.1
  obtain ⟨ha,hb⟩ := close_angles hu hv he hh
  have hs : d ≤ sin (d*v) := by
    have h := half_sine (t:=d*v) ⟨mul_pos hp (by linarith [hv.1]),by nlinarith [hh.2,hv.2]⟩
    nlinarith [hv.1]
  rw [wave_add,wave_add,← hx] at hy
  have hq : (across k v - across k u)*sin (d*v) =
      -(wave k u)*(cos (d*v)-cos (d*u))-across k u*(sin (d*v)-sin (d*u)) := by linarith
  have hl := slope_sin (d*v) (d*u)
  rw [abs_of_pos ha,← mul_sub,abs_of_pos (mul_pos hp (sub_pos.mpr he))] at hl
  apply le_of_mul_le_mul_right _ hp
  apply (mul_le_mul_of_nonneg_left hs (abs_nonneg (across k v - across k u))).trans
  rw [← abs_of_pos (hp.trans_le hs),← abs_mul,hq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (wave k u)),
    mul_le_mul_of_nonneg_right hd ha.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ |wave k u| * d by positivity)]

end Water.Track
