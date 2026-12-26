import Water.NoTrio

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

/-! Near 99 the gain starts from rest. A change of phase by one
revolution therefore changes the transverse amplitude by very little. -/

theorem wave_zero : wave spacing 99 = 0 := by
  rw [wave,Thread.gain,smoothTransition.zero_of_nonpos (by norm_num : (99:ℝ)-99 ≤ 0)]
  ring

theorem wave_slowly :
    ∃ r ∈ Ioo (99:ℝ) 99.2, 0 < wave spacing r ∧
      ∀ x ∈ Icc (99:ℝ) r, ∀ y ∈ Icc (99:ℝ) r,
      |wave spacing y - wave spacing x| ≤ 1/1000000 * |y-x| := by
  have hc : ContDiff ℝ ∞ (wave spacing) := by
    unfold wave Thread.gain
    fun_prop
  have hmin : IsLocalMin Thread.gain 99 := by
    filter_upwards with y
    rw [Thread.gain,smoothTransition.zero_of_nonpos (by norm_num : (99:ℝ)-99 ≤ 0)]
    exact (Thread.gain_bound y).1
  have hd : deriv (wave spacing) 99 = 0 := by
    rw [(Survey.wave_deriv spacing 99).deriv,Survey.steep,hmin.deriv_eq_zero,Thread.gain,
      smoothTransition.zero_of_nonpos (by norm_num : (99:ℝ)-99 ≤ 0)]
    ring
  have ht := hc.continuous_deriv (by simp)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (ht.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖deriv (wave spacing) 99‖ < 1/1000000 by rw [hd,norm_zero];norm_num)))
  let r := 99 + min (ε/2) (1/10)
  have hr : r ∈ Ioo (99:ℝ) 99.2 := by
    unfold r
    constructor
    · exact lt_add_of_pos_right _ (by positivity)
    · linarith [min_le_right (ε/2) (1/10)]
  refine ⟨r,hr,?_,fun x hx y hy => ?_⟩
  · have hs : spacing*r ∈ Ioo (0:ℝ) π := by
      unfold spacing
      exact ⟨mul_pos (by positivity) (by linarith [hr.1]), by nlinarith [hr.2,pi_pos]⟩
    have hu := smoothTransition.pos_of_pos (show 0 < r-99 by linarith [hr.1])
    exact mul_pos (mul_pos two_pos hu) (sin_pos_of_mem_Ioo hs)
  · have hh (z : ℝ) (hz : z ∈ Icc 99 r) : ‖deriv (wave spacing) z‖ ≤ 1/1000000 := by
      apply le_of_lt
      apply h
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      have hw := hz.2
      unfold r at hw
      linarith [min_le_left (ε/2) (1/10)]
    simpa only [Real.norm_eq_abs] using (convex_Icc (99:ℝ) r).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hc.differentiable (by simp) z) hh hx hy

theorem pick_angle :
    ∃ c > (0:ℝ), ∀ k > (129:ℝ), ∀ b > (0:ℝ), b + 1/(10000*k) < c →
      ∃ v ∈ Ioo (99:ℝ) 99.2, (∃ m : ℤ, k*v = √k + m*(2*π)) ∧
        b < wave spacing v ∧ wave spacing v < b + 1/(1000*k) := by
  obtain ⟨r,hr,hh,h⟩ := wave_slowly
  refine ⟨_,hh,fun k hk b hb hb' => ?_⟩
  have hp : 0 < k := by linarith
  have hc : Continuous (wave spacing) := by unfold wave Thread.gain;fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hr.1.le hc.continuousOn
    (show b+1/(10000*k) ∈ Icc (wave spacing 99) (wave spacing r) from
      ⟨by rw [wave_zero];positivity,hb'.le⟩)
  let m := ⌊(k*x-√k)/(2*π)⌋
  let v : ℝ := (√k+m*(2*π))/k
  have hv : k*v = √k+m*(2*π) := mul_div_cancel₀ _ hp.ne'
  have h₁ := (le_div_iff₀ (by positivity : 0 < 2*π)).mp
    (show (m:ℝ) ≤ (k*x-√k)/(2*π) from Int.floor_le _)
  have h₂ := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp
    (show (k*x-√k)/(2*π) < (m:ℝ)+1 from Int.lt_floor_add_one _)
  have hz : v ≤ x := le_of_mul_le_mul_left (by linarith : k*v ≤ k*x) hp
  have hgap : x - v < 8/k := by
    rw [lt_div_iff₀ hp]
    linarith [pi_le_four]
  have h₃ := h 99 ⟨le_rfl,hr.1.le⟩ x hx
  rw [he,wave_zero,sub_zero,abs_of_nonneg (sub_nonneg.mpr hx.1)] at h₃
  have h₄ := (le_abs_self _).trans h₃
  have hz' : 99 < v := by
    rw [show 1/(10000*k) = (8/k)/80000 by ring] at h₄
    linarith [show 0 < 8/k by positivity]
  have h₅ := h x hx v ⟨hz'.le,hz.trans hx.2⟩
  rw [he,abs_of_nonpos (sub_nonpos.mpr hz)] at h₅
  have hl := abs_le.mp h₅
  rw [show 1/(10000*k) = (8/k)/80000 by ring] at hl
  refine ⟨v,⟨hz',hz.trans_lt (hx.2.trans_lt hr.2)⟩,⟨m,hv⟩,?_,?_⟩
  · linarith [hl.1,show 0 < 8/k by positivity]
  · rw [show 1/(1000*k) = (8/k)/8000 by ring]
    linarith [hl.2,show 0 < 8/k by positivity]

end Water.Track
