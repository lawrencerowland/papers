import Water.DoubleCut

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

/-! Choose one genuine location of change that will work however
close the two standard marks are placed. The height there is withheld. -/

theorem nonzero_slow {m : ℕ} (hm : 128 ≤ (m:ℝ)*π) :
    sin (√(m*π)) ≠ 0 := by
  rw [sin_ne_zero_iff]
  intro n he
  have hn : n ≠ 0 := by
    intro hn
    rw [hn,Int.cast_zero,zero_mul] at he
    exact (sqrt_pos_of_pos (show 0 < (m:ℝ)*π by linarith)).ne he
  apply (irrational_pi.intCast_mul (pow_ne_zero 2 hn)).ne_int (m:ℤ)
  apply mul_right_cancel₀ pi_pos.ne'
  push_cast
  calc
    _ = (n*π)^2 := by ring
    _ = _ := by rw [he,sq_sqrt (by positivity)]

theorem nonzero_fast {m : ℕ} (hm : 128 ≤ (m:ℝ)*π)
    (hk : Grid k) (hv : 99 < v) (hz : sin (k*v) = 0) :
    sin ((m*π)*v) ≠ 0 := by
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp hk.still
  obtain ⟨j,hj⟩ := sin_eq_zero_iff.mp hz
  have hp : 0 < k := by linarith [hk.big]
  have hq : 0 < v := by linarith
  have hn' : n ≠ 0 := by
    intro he
    rw [he,Int.cast_zero,zero_mul] at hn
    exact (sqrt_pos_of_pos hp).ne hn
  have hk' : k = (n*π)^2 := by rw [hn,sq_sqrt hp.le]
  rw [sin_ne_zero_iff]
  intro a ha
  have ha' : a ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_mul] at ha
    exact (mul_pos (by linarith : 0 < (m:ℝ)*π) hq).ne ha
  have hx : (a:ℝ) = m*v := mul_right_cancel₀ pi_pos.ne' (by linarith)
  apply (irrational_pi.intCast_mul (mul_ne_zero (pow_ne_zero 2 hn') ha')).ne_int (m*j)
  apply mul_right_cancel₀ pi_pos.ne'
  push_cast
  calc
    _ = (m:ℝ)*(k*v) := by rw [hx,hk'];ring
    _ = _ := by rw [← hj];ring

theorem change_at_mark (hk : 128 ≤ k) (hz : unitShift k u ≠ 0) :
    landscape u (centreMark k) ≠ reference (centreMark k) := by
  have hw : unitShift k 99 = 0 := by
    rw [fast_site hk le_rfl,Thread.gain,smoothTransition.zero_of_nonpos
      (by norm_num : (99:ℝ)-99 ≤ 0)]
    ring
  intro h
  rcases read_zero (u:=99) (v:=u) hk (by rw [hw];norm_num) h.symm with hc|hc <;>
    exact hz (by linarith)

theorem both_changed {m : ℕ} (hm : 128 ≤ (m:ℝ)*π)
    (hk : Grid k) (hu : u ∈ Ioo (97:ℝ) 98) (hv : v ∈ Ioo (99:ℝ) 99.2)
    (hz : sin (k*v) = 0) :
    landscape u (centreMark (m*π)) ≠ reference (centreMark (m*π)) ∧
    landscape v (centreMark (m*π)) ≠ reference (centreMark (m*π)) := by
  constructor
  · apply change_at_mark hm
    rw [unitShift,slow_at (by linarith [hu.2]) hm,amplitude,RootRidge.gain_one hu.2.le]
    have hh : 0 ≤ RootRidge.bonus u := (RootRidge.bonus_bound _).1
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by positivity) (nonzero_slow hm))
  · apply change_at_mark hm
    rw [fast_site hm hv.1.le]
    have h : 0 < Thread.gain v := smoothTransition.pos_of_pos (by linarith [hv.1])
    exact mul_ne_zero (by positivity) (nonzero_fast hm hk hv.1 hz)

theorem frame_after (hk : 128 ≤ k) (hu : u ∈ Icc (97:ℝ) 100) :
    ∃ t : ℝ, k⁻¹ < t ∧ Compass.index t = u ∧
      ∀ x : ℝ, x ≤ k⁻¹ → ∀ y : ℝ, film t (x,y) = landscape u (x,y) := by
  let s := (2*u-197)/3
  let r := arcsin s + 2*π
  have hr : 0 < r := by unfold r;linarith [neg_pi_div_two_le_arcsin s,pi_pos]
  have ht : k⁻¹ < r⁻¹ := (inv_lt_inv₀ (by linarith) hr).mpr
    (by unfold r;linarith [arcsin_le_pi_div_two s,pi_le_four])
  have hi : Compass.index r⁻¹ = u := by
    rw [Compass.index,if_pos (inv_pos.mpr hr),Movie.setting,inv_inv,show r=arcsin s + 2*π by rfl,
      sin_add_two_pi,sin_arcsin (by unfold s;linarith [hu.1]) (by unfold s;linarith [hu.2])]
    unfold dial s;ring
  refine ⟨r⁻¹,ht,hi,fun x hx y => ?_⟩
  rw [Compass.full (p := (x,y)) (hx.trans_lt ht) (inv_pos.mpr hr),hi]

end Water.Track
