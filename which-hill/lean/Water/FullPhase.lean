import Water.SideSlope

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Uniform bounds near a grid line and recovery from three signed
coordinates. Here j, i and k are reciprocal distances. -/

theorem StripGrid.near (hg : StripGrid k d) (hi : |i-k| ≤ d) : 128 ≤ i := by
  linarith [(abs_le.mp hi).1,hg.big,hg.tiny]

theorem move_wave (hu : u ∈ Icc (99:ℝ) 100) (hi : |i-k| ≤ d)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    |2*Thread.gain u*f (i*u) - 2*Thread.gain u*f (k*u)| ≤ 200*d := by
  have hp := (Thread.gain_bound u).1
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 2*Thread.gain u by linarith)]
  have h := hf (i*u) (k*u)
  rw [← sub_mul,abs_mul,abs_of_pos (show 0 < u by linarith [hu.1])] at h
  have hh := mul_le_mul hi hu.2 (show 0 ≤ u by linarith [hu.1]) ((abs_nonneg _).trans hi)
  have h₁ : 2*Thread.gain u ≤ 2 := by linarith [(Thread.gain_bound u).2]
  linarith [mul_le_mul h₁ (h.trans hh) (abs_nonneg _) (by norm_num)]

theorem slow_bound (hg : StripGrid k d) (hi : |i-k| ≤ d) (hu : u ≤ 99) :
    |unitShift i u| ≤ 2*d := by
  have ht := hg.near hi
  have hp : 0 < i := by linarith
  have hq : 0 < k := by linarith [hg.big]
  have hi' : 4 ≤ √i := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hw : |√i-√k| ≤ d := by
    have h : |√i-√k| * (√i+√k) ≤ d := by
      rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg i) (sqrt_nonneg k)),← abs_mul,
        mul_comm (√i-√k),← sq_sub_sq,sq_sqrt hp.le,sq_sqrt hq.le]
      exact hi
    nlinarith [abs_nonneg (√i-√k),sqrt_nonneg k]
  have hc := slope_sin (√i) (√k)
  rw [hg.still,sub_zero] at hc
  rw [swing_abs ht hu]
  have ha : 16*amplitude u (√i) ≤ 2 := by linarith [(range_amp u hi').2]
  exact mul_le_mul ha (hc.trans hw) (abs_nonneg _) (by norm_num)

theorem StripGrid.step (hg : StripGrid k d) (hi : |i-k| ≤ d) (hu : u ∈ Icc (97:ℝ) 100) :
    |unitShift i u-unitShift k u| ≤ 200*d := by
  rcases le_total u 99 with hl|hl
  · rw [slow_zero hg.toGrid hl,sub_zero]
    linarith [slow_bound hg hi hl,hg.pos]
  rw [fast_site (hg.near hi) hl,fast_site (by linarith [hg.big]) hl]
  exact move_wave ⟨hl,hu.2⟩ hi slope_sin

theorem StripGrid.upper (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100) :
    |unitShift k u|+10000*d < 2 := by
  rcases le_total u 99 with hl|hl
  · rw [slow_zero hg.toGrid hl,abs_zero]
    linarith [hg.tiny]
  rw [fast_site (by linarith [hg.big]) hl]
  exact hg.wall _ ⟨hl,hu.2⟩

theorem moving_across (hu : u ∈ Icc (99:ℝ) 100) (hi : |i-k| ≤ d) :
    |across i u-across k u| ≤ 200*d := by
  apply move_wave hu hi (f:=cos)
  intro x y
  have hh := slope_sin (x+π/2) (y+π/2)
  rwa [sin_add_pi_div_two,sin_add_pi_div_two,add_sub_add_right_eq_sub] at hh

theorem signed_three (hg : StripGrid k d) (hu : u ∈ Icc (99:ℝ) 100)
    (hv : v ∈ Icc (99:ℝ) 100) (he : u < v) (hx : wave k u = wave k v)
    (hy : wave (k+d) u = wave (k+d) v) (hz : wave (k-d) u = wave (k-d) v) : False := by
  have hd := hg.pos
  have ht := hg.tiny
  have ha : 0 < d*u := mul_pos hd (by linarith [hu.1])
  have hb : d*u < d*v := mul_lt_mul_of_pos_left he hd
  have hc : d*v < 1 := by nlinarith [hv.2]
  have hh : ∀ t : ℝ, wave (k+d) t + wave (k-d) t = 2*wave k t*cos (d*t) := by
    intro t
    rw [wave_add,sub_eq_add_neg,wave_add,neg_mul,cos_neg,sin_neg]
    ring
  have hr := hh v
  rw [← hx,← hy,← hz,hh] at hr
  have hn : cos (d*v) < cos (d*u) := strictAntiOn_cos
    ⟨ha.le,by linarith [half_turn]⟩ ⟨by linarith,by linarith [half_turn]⟩ hb
  have hm : wave k u = 0 := by
    by_contra hl
    exact hn.ne' (mul_left_cancel₀ (mul_ne_zero two_ne_zero hl) hr)
  have ht := circle_wave k u
  have ht' := circle_wave k v
  rw [hm] at ht
  rw [← hx,hm] at ht'
  have hi : |across k u| < |across k v| := by
    nlinarith [(Thread.gain_bound u).1,scaling hu hv he,abs_nonneg (across k v),
      sq_abs (across k u),sq_abs (across k v)]
  have hp := sin_pos_of_pos_of_lt_pi ha (by linarith [half_turn])
  have hi' : sin (d*u) < sin (d*v) := strictMonoOn_sin
    ⟨by linarith [half_turn],by linarith [half_turn]⟩
    ⟨by linarith [half_turn],by linarith [half_turn]⟩ hb
  rw [wave_add,wave_add,← hx,hm,zero_mul,zero_mul,zero_add,zero_add] at hy
  have hs := congrArg abs hy
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (hp.trans hi')] at hs
  exact (mul_lt_mul_of_pos_right hi hp).not_ge (by
    linarith [mul_le_mul_of_nonneg_left hi'.le (abs_nonneg (across k v))])

end Water.Track
