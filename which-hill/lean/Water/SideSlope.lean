import Water.SafeBand

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Two signed coincidences at nearby frequencies force the cosine
coordinate to be small. Trigonometric differences avoid differentiating
the very flat transition function. -/

theorem close_angles (hu : u ∈ Icc (99:ℝ) 100) (hv : v ∈ Icc (99:ℝ) 100)
    (he : u < v) (hh : h ∈ Ioo (0:ℝ) (1/10000)) :
    0 < sin (h*v) - sin (h*u) ∧
    |cos (h*v)-cos (h*u)| ≤ 200*h*(sin (h*v)-sin (h*u)) := by
  let m := (h*v+h*u)/2
  let z := (h*v-h*u)/2
  have hp := hh.1
  have ha := mul_lt_mul_of_pos_left he hp
  have hb : 0 < h*u := mul_pos hp (by linarith [hu.1])
  have hc : h*v ≤ 100*h := by nlinarith [hv.2]
  have hm : 0 < m := by unfold m;linarith
  have hm' : m ≤ 100*h := by unfold m;linarith
  have hm'' : m < 1/2 := by linarith [hh.2]
  have hz : 0 < z := by unfold z;linarith
  have hz' : z < 1 := by unfold z;linarith [hh.2]
  have hs := sin_pos_of_pos_of_lt_pi hz (by linarith [half_turn])
  have ht := sin_pos_of_pos_of_lt_pi hm (by linarith [half_turn])
  have hcos := cos_pos_of_mem_Ioo
      (show m ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [half_turn],by linarith [half_turn]⟩)
  have hhalf : 1/2 < cos m := by nlinarith [sin_sq_add_cos_sq m,sin_le hm.le]
  rw [sin_sub_sin,cos_sub_cos]
  change 0 < 2 * sin z * cos m ∧ |-2 * sin m * sin z| ≤ 200*h*(2*sin z*cos m)
  refine ⟨by positivity,?_⟩
  rw [abs_of_neg (by nlinarith [mul_pos ht hs] : -2 * sin m * sin z < 0)]
  have hr : sin m ≤ 200*h*cos m := by nlinarith [sin_le hm.le]
  nlinarith [mul_le_mul_of_nonneg_left hr hs.le]

theorem wave_add (k h u : ℝ) :
    wave (k+h) u = wave k u * cos (h*u) + across k u * sin (h*u) := by
  unfold wave across
  rw [add_mul k h,sin_add]
  ring

theorem fast_pair (hu : u ∈ Icc (99:ℝ) 100) (hv : v ∈ Icc (99:ℝ) 100)
    (he : u < v) (hh : h ∈ Ioo (0:ℝ) (1/10000))
    (hx : wave i u = wave i v) (hy : wave (i+h) u = wave (i+h) v) :
    |across i u| ≤ 400*h := by
  have h₀ := (Thread.gain_bound u).1
  have h₁ := scaling hu hv he
  have ht : |across i u| < |across i v| := by
    have h₂ := circle_wave i v
    rw [← hx] at h₂
    nlinarith [circle_wave i u,abs_nonneg (across i v),
      sq_abs (across i u),sq_abs (across i v)]
  have hs := sin_pos_of_pos_of_lt_pi
    (show 0 < h*u from mul_pos hh.1 (by linarith [hu.1]))
    (by nlinarith [hu.2,hh.1,hh.2,half_turn])
  obtain ⟨ha,hb⟩ := close_angles hu hv he hh
  have hc : 0 < sin (h*v) := by linarith
  rw [wave_add,wave_add,← hx] at hy
  have hq : across i v * sin (h*v) - across i u * sin (h*u) =
      -(wave i u)*(cos (h*v)-cos (h*u)) := by linarith
  have hz := abs_sub_abs_le_abs_sub (across i v * sin (h*v)) (across i u * sin (h*u))
  rw [hq,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hc,abs_of_pos hs] at hz
  have hw : |wave i u| ≤ 2 := by linarith [wave_est i u,(Thread.gain_bound u).2]
  have hw' := mul_le_mul hw hb (abs_nonneg _) (by norm_num)
  apply le_of_mul_le_mul_right _ ha
  linarith [mul_lt_mul_of_pos_right ht hc]

end Water.Track
