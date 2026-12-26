import Water.Tolerance

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! A grid whose middle phase does not meet either limiting amplitude
at a sine extremum. The inequalities are uniform on the entire high
part of the dial. All shifts are in units of the ridge half-width. -/

def wave (k u : ℝ) := 2*Thread.gain u*sin (k*u)
def across (k u : ℝ) := 2*Thread.gain u*cos (k*u)

theorem circle_wave (k u : ℝ) :
    wave k u ^ 2 + across k u ^ 2 = (2*Thread.gain u)^2 := by
  unfold wave across
  linear_combination (2*Thread.gain u)^2 * sin_sq_add_cos_sq (k*u)

theorem wave_est (k u : ℝ) : |wave k u| ≤ 2*Thread.gain u := by
  have hp := (Thread.gain_bound u).1
  rw [wave,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*Thread.gain u)]
  exact mul_le_of_le_one_right (by linarith) (abs_sin_le_one _)

theorem nonflat (he : sin (k*(2*u)) ≠ 0) : across k u ≠ 0 ∨ Thread.gain u = 0 := by
  by_cases hz : Thread.gain u = 0
  · exact Or.inr hz
  left
  unfold across
  apply mul_ne_zero (mul_ne_zero two_ne_zero hz)
  intro hn
  apply he
  rw [show k*(2*u) = 2*(k*u) by ring, sin_two_mul, hn, mul_zero]

theorem extra_grid (M : ℝ) : ∃ k > M, Grid k ∧ sin (k*200) ≠ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 129 M)
  obtain ⟨hh,hj⟩ := max_lt_iff.mp hn
  have hp : (0:ℝ) < n := by linarith
  have hm : (n:ℝ) < (n*π)^2 := by
    have h : (n:ℝ) < n*π := by nlinarith [half_turn]
    nlinarith
  have ok (m : ℕ) (hm : 0 < m) : sin ((n*π)^2*m) ≠ 0 := by
    rw [sin_ne_zero_iff]
    intro b hb
    have h₁ : n ≠ 0 := by exact_mod_cast hp.ne'
    have h₂ : (m*n^2 : ℕ) ≠ 0 := by positivity
    apply (irrational_pi.natCast_mul h₂).ne_int b
    apply mul_right_cancel₀ (Real.pi_pos.ne')
    rw [hb]
    push_cast
    ring
  refine ⟨_,hj.trans hm,⟨hh.trans hm,?_,?_⟩,?_⟩
  · rw [sqrt_sq (by positivity : (0:ℝ) ≤ n*π),sin_nat_mul_pi]
  · simpa using ok 199 (by norm_num)
  simpa using ok 200 (by norm_num)

def bufferSize (k u : ℝ) :=
  min (2-|wave k u|) (|(|wave k u|-1)|+|across k u|)

theorem buffer_pos (hg : Grid k) (hh : sin (k*200) ≠ 0)
    (hu : u ∈ Icc (99:ℝ) 100) : 0 < bufferSize k u := by
  have hp := Thread.gain_bound u
  have hx := wave_est k u
  have he := circle_wave k u
  unfold bufferSize
  apply lt_min
  · by_contra! hn
    have h : Thread.gain u = 1 := by linarith [hp.2]
    have h₁ : Thread.gain 100 = 1 := smoothTransition.one_of_one_le (by norm_num)
    have hv : u = 100 := scaling.injOn hu ⟨by norm_num,le_rfl⟩ (h.trans h₁.symm)
    have hs := nonflat (k:=k) (u:=u) (by rw [hv];norm_num;exact hh)
    have hw : |wave k u| = 2 := by linarith [hp.2]
    have hc : across k u = 0 := by
      rw [h] at he
      nlinarith [sq_abs (wave k u)]
    exact hs.elim (fun e => e hc) (by rintro e;linarith)
  by_contra! hn
  have hc := abs_eq_zero.mp (show |across k u| = 0 by
    linarith [abs_nonneg (across k u),abs_nonneg (|wave k u|-1)])
  have hw := abs_eq_zero.mp (show |(|wave k u|-1)| = 0 by
    linarith [abs_nonneg (across k u),abs_nonneg (|wave k u|-1)])
  have h : Thread.gain u = 1/2 := by
    rw [hc] at he
    nlinarith [hp.1,sq_abs (wave k u)]
  have hv : u = 199/2 := scaling.injOn hu ⟨by norm_num,by norm_num⟩ (h.trans Thread.half_gain.symm)
  have hs := nonflat (k:=k) (u:=u) (by rw [hv];norm_num;exact hg.edge)
  exact hs.elim (fun e => e hc) (by rintro e;linarith)

structure StripGrid (k d : ℝ) : Prop extends Grid k where
  pos : 0 < d
  tiny : d < 1/100000
  wall : ∀ u ∈ Icc (99:ℝ) 100, |wave k u| + 10000*d < 2
  free : ∀ u ∈ Icc (99:ℝ) 100, 10000*d < |(|wave k u|-1)|+|across k u|

theorem choose_strip (M : ℝ) : ∃ k > M, ∃ d, StripGrid k d := by
  obtain ⟨k,hM,hg,hh⟩ := extra_grid M
  have hw : Continuous (wave k) := by
    have hg : Continuous Thread.gain := smoothTransition.continuous.comp (continuous_id.sub continuous_const)
    unfold wave
    fun_prop
  have ha : Continuous (across k) := by
    have hg : Continuous Thread.gain := smoothTransition.continuous.comp (continuous_id.sub continuous_const)
    unfold across
    fun_prop
  have hb : Continuous (bufferSize k) :=
    (continuous_const.sub hw.abs).min ((hw.abs.sub continuous_const).abs.add ha.abs)
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (99:ℝ) ≤ 100)) hb.continuousOn
  have hp := buffer_pos hg hh hu
  obtain ⟨d,hd,hm⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/100000)
    (show 0 < bufferSize k u / 10000 by positivity))
  refine ⟨k,hM,d,hg,hd,(lt_min_iff.mp hm).1,?_,?_⟩
  · intro v hv
    have hi := (show bufferSize k u ≤ bufferSize k v from hmin hv).trans (min_le_left _ _)
    linarith [(lt_min_iff.mp hm).2]
  intro v hv
  have hi := (show bufferSize k u ≤ bufferSize k v from hmin hv).trans (min_le_right _ _)
  linarith [(lt_min_iff.mp hm).2]

end Water.Track
