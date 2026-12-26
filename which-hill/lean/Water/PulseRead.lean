import Water.FourSpots

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Compass
open Paired Paired.Sard

open Last SixCases LocalView Movie

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Thread (gain gain_bound)

/-! For the second part of the dial, sample three equally spaced
frequencies. The sum of the two outer readings gives a cosine once
the middle reading is known. Deal separately with a node. -/

def waveAt (u k : ℝ) := gain u * sin (k*u)/8

variable {k : ℝ}

theorem high_wave (hu : 99 ≤ u) (hk : 128 ≤ k) :
    location u k⁻¹ = waveAt u k := by
  have hh : k⁻¹ ≤ 1/128 := by rw [one_div];exact inv_anti₀ (by norm_num) hk
  rw [late hu,Thread.centre_near _ hh,Thread.wave,inv_inv,mul_comm u,waveAt]

theorem two_sides (u k : ℝ) :
    waveAt u (k-1/100) + waveAt u (k+1/100) = 2 * waveAt u k * cos (u/100) := by
  unfold waveAt
  rw [show (k-1/100)*u = k*u-u/100 by ring,show (k+1/100)*u = k*u+u/100 by ring,
    sin_add,sin_sub]
  ring

theorem scaling : StrictMonoOn gain (Icc (99:ℝ) 100) := by
  intro u hu v hv h
  exact step_strict ⟨by linarith [hu.1],by linarith [hu.2]⟩
    ⟨by linarith [hv.1],by linarith [hv.2]⟩ (by linarith)

theorem half_turn : 1 ≤ π/2 := by simpa using sin_le (show 0 ≤ π/2 by positivity)

theorem key_order : StrictMonoOn (fun u => gain u * sin (u/100)/8) (Icc (99:ℝ) 100) := by
  have hp := half_turn
  intro u hu v hv h
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < u/100 by linarith [hu.1])
    (by linarith [hu.2])
  have hm := strictMonoOn_sin (show u/100 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [hu.1],by linarith [hu.2]⟩) (show v/100 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [hv.1],by linarith [hv.2]⟩) (by linarith)
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact (mul_lt_mul_of_pos_right (scaling hu hv h) hs).trans_le
    (mul_le_mul_of_nonneg_left hm.le (gain_bound v).1)

theorem node {a : ℝ} (hh : sin a = 0) : |cos a| = 1 := by
  have h := sin_sq_add_cos_sq a
  rw [hh] at h
  nlinarith [sq_abs (cos a),abs_nonneg (cos a)]

theorem next_node (hu : u ∈ Icc (99:ℝ) 100) (he : waveAt u k = 0) :
    |waveAt u (k+1/100)| = gain u * sin (u/100)/8 := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < u/100 by linarith [hu.1])
    (by linarith [hu.2,half_turn])
  have hg := (gain_bound u).1
  unfold waveAt at *
  rw [div_eq_zero_iff,mul_eq_zero] at he
  rcases he with (h|h)|h
  · simp [h]
  · rw [show (k+1/100)*u = k*u+u/100 by ring,sin_add,h,zero_mul,zero_add,
      abs_div,abs_mul,abs_mul,node h,abs_of_nonneg hg,abs_of_pos hs,one_mul,abs_of_pos (by norm_num)]
  norm_num at h

theorem high_unique (hu : u ∈ Icc (99:ℝ) 100) (hv : v ∈ Icc (99:ℝ) 100)
    (h₀ : waveAt u k = waveAt v k)
    (h₁ : waveAt u (k-1/100) = waveAt v (k-1/100))
    (h₂ : waveAt u (k+1/100) = waveAt v (k+1/100)) : u = v := by
  by_cases h : waveAt u k = 0
  · exact key_order.injOn hu hv ((next_node hu h).symm.trans
      ((congrArg abs h₂).trans (next_node hv (h₀.symm.trans h))))
  have he := two_sides v k
  rw [← h₁,← h₂,← h₀,two_sides] at he
  have hc := mul_left_cancel₀ (mul_ne_zero two_ne_zero h) he
  have hp := half_turn
  have hd := strictAntiOn_cos.injOn ⟨by linarith [hu.1],by linarith [hu.2]⟩
    ⟨by linarith [hv.1],by linarith [hv.2]⟩ hc
  linarith

theorem repeat_node (he : waveAt u k = 0) (a : ℝ) :
    waveAt u (a+2*k) = waveAt u a := by
  unfold waveAt at *
  rw [div_eq_zero_iff,mul_eq_zero] at he
  rcases he with (h|h)|h
  · simp [h]
  · have hh := sin_sq_add_cos_sq (k*u)
    rw [h] at hh
    rw [show (a+2*k)*u = a*u + 2*(k*u) by ring,sin_add,sin_two_mul,cos_two_mul',
      h,show cos (k*u)^2 = 1 by linarith]
    ring
  norm_num at h

end Water.Compass
