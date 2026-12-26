import Water.OwnWalk

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! The same finite route will work on three kinds of hill. On
the reference hill we can even make it spend exactly 400. Near
the join write y=t² and wiggle by 4t² sin(1/t). -/

open RootRidge (wiggle wiggle_rate q_rate)
open Echo (bump_smooth q q_pos base correction correction_cont correction_zero
  crest_smooth crest_pos crest_at_zero den_pos cost_derivative)

def fraction (t : ℝ) := bump (4 * wiggle t)
def surplus (t : ℝ) := q (t^2)*fraction t*Echo.crest (t^2) - q (t^2)^2*base (t^2)

theorem wiggle_diff (t : ℝ) : DifferentiableAt ℝ wiggle t := by
  rcases wiggle_rate t with h|⟨rfl,h⟩ <;> exact h.differentiableAt

theorem wiggle_cont : Continuous wiggle :=
  continuous_iff_continuousAt.mpr fun t => (wiggle_diff t).continuousAt

theorem fraction_diff (t : ℝ) : DifferentiableAt ℝ fraction t :=
  (bump_smooth.differentiable (by simp) _).comp t ((wiggle_diff t).const_mul 4)

theorem steady : Continuous fraction :=
  continuous_iff_continuousAt.mpr fun t => (fraction_diff t).continuousAt

theorem full_top : fraction 0 = 1 := by
  simp [fraction,bump,wiggle]

theorem limited_speed :
    ∃ C ≥ (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), |deriv fraction t| ≤ C := by
  have hc : Continuous (fun t : ℝ => |deriv bump (4*wiggle t)|) :=
    ((bump_smooth.continuous_deriv (by simp)).comp
      (continuous_const.mul wiggle_cont)).abs
  let K := |deriv bump (4*wiggle 0)| + 1
  have hk : 0 ≤ K := by unfold K;positivity
  have hh := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (gt_mem_nhds (show |deriv bump (4*wiggle 0)| < K from lt_add_one _))
  refine ⟨K*12,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),hh] with t ht h
  change |deriv bump (4*wiggle t)| < K at h
  have hw := (wiggle_rate t).resolve_right (fun he => ht.1.ne' he.1)
  have hw' := (bump_smooth.differentiable (by simp) (4*wiggle t)).hasDerivAt.comp t
    (hw.const_mul 4)
  have he : |2*t*sin t⁻¹-cos t⁻¹| ≤ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*t by linarith [ht.1])]
    linarith [abs_cos_le_one t⁻¹,ht.2,
      mul_le_of_le_one_right (show 0 ≤ 2*t by linarith [ht.1]) (abs_sin_le_one t⁻¹)]
  change |deriv (bump ∘ (fun z => 4*wiggle z)) t| ≤ _
  rw [hw'.deriv,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul h.le (by linarith) (by positivity) hk

theorem room :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ fraction t/(2*t^3) + deriv fraction t := by
  obtain ⟨C,hC,hK⟩ := limited_speed
  have hl : Continuous (fun t => (1+C)*(2*t^3)) := by fun_prop
  have h := (hl.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (gt_mem_nhds (show (1+C)*(2*(0:ℝ)^3) < 1/2 by norm_num))
  have hi := (steady.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (lt_mem_nhds (show 1/2 < fraction 0 by rw [full_top];norm_num))
  filter_upwards [hK,h,hi,self_mem_nhdsWithin] with t ht hy hx hp
  have hp' : 0 < t := hp
  have hh : 1+C ≤ fraction t/(2*t^3) :=
    (le_div_iff₀ (by positivity)).mpr (le_trans (le_of_lt hy) (le_of_lt hx))
  linarith [(abs_le.mp ht).1]


theorem climbs :
    ∀ᶠ t in 𝓝[>] (0:ℝ), DifferentiableAt ℝ surplus t ∧ 0 < deriv surplus t := by
  have hd : 0 < deriv Echo.crest 0 := by
    rw [crest_at_zero.deriv]
    exact mul_pos (by norm_num) (den_pos _)
  have hsq : Continuous (fun t : ℝ => t^2) := by fun_prop
  have hc : Continuous (fun t : ℝ => Echo.crest (t^2)-2*t*correction (t^2)) :=
    (crest_smooth.continuous.comp hsq).sub
      ((continuous_const.mul continuous_id').mul (correction_cont.comp hsq))
  have hj : 0 < Echo.crest ((0:ℝ)^2)-2*0*correction (0^2) := by simpa using crest_pos
  have hz := (crest_smooth.continuous.comp hsq).continuousWithinAt (x := 0) (s := Ioi 0)
  have hz' := ((crest_smooth.continuous_deriv (by simp)).comp hsq).continuousWithinAt
    (x := 0) (s := Ioi 0)
  filter_upwards [room,self_mem_nhdsWithin,
    (hc.continuousWithinAt (x := 0)).eventually (lt_mem_nhds hj),
    hz.eventually (lt_mem_nhds (show 0 < Echo.crest ((0:ℝ)^2) by simpa using crest_pos)),
    hz'.eventually (lt_mem_nhds (show 0 < deriv Echo.crest ((0:ℝ)^2) by simpa using hd))]
      with t h hp hj' hz₁ hz₂
  have ht : 0 < t := hp
  have hs : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hq : HasDerivAt (fun t : ℝ => q (t^2)) (q (t^2)/(2*t^3)) t := by
    convert (q_rate (show 0 < t^2 by positivity)).comp (h := fun t : ℝ => t^2) t hs using 1
    field_simp
    ring
  have hf := ((hq.fun_mul (fraction_diff t).hasDerivAt).fun_mul
    ((crest_smooth.differentiable (by simp) _).hasDerivAt.comp (h := fun t : ℝ => t^2) t hs)).fun_sub
      ((cost_derivative (t^2)).comp (h := fun t : ℝ => t^2) t hs)
  change 0 < Echo.crest (t^2) at hz₁
  change 0 < Echo.crest (t^2)-2*t*correction (t^2) at hj'
  change 0 < deriv Echo.crest (t^2) at hz₂
  have hq' : 0 < q (t^2) := q_pos (by positivity)
  have hn : 0 ≤ fraction t := (bump_bound _).1
  have hh : q (t^2) ≤ q (t^2)/(2*t^3)*fraction t + q (t^2)*deriv fraction t := by
    convert mul_le_mul_of_nonneg_left h hq'.le using 1 <;> ring
  refine ⟨hf.differentiableAt,?_⟩
  change deriv (fun t => q (t^2)*fraction t*(Echo.crest ∘ (fun t : ℝ => t^2)) t -
    ((fun t => q t ^ 2 * base t) ∘ (fun t : ℝ => t^2)) t) t > 0
  rw [hf.deriv]
  simp only [Function.comp_apply]
  linarith [mul_le_mul_of_nonneg_right hh hz₁.le,mul_pos hq' hj',
    mul_nonneg (mul_nonneg hq'.le hn) (mul_pos hz₂ (show 0 < 2*t by positivity)).le]


theorem slope_at (ht : 0 < t) (hs : t^2 ≤ 1/128) :
    raw 0 (4*wiggle t,t^2) = 400 + surplus t := by
  have hx : |4*wiggle t| ≤ 8/5 := by
    unfold wiggle
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [mul_le_of_le_one_right (sq_nonneg t) (abs_sin_le_one t⁻¹)]
  have he := Echo.height (u:=99) hx ⟨by positivity,hs⟩
  have hg : Thread.gain 99 = 0 := by simp [Thread.gain]
  have hb : Thread.bank 99 = raw 0 := by
    funext p
    simp [Thread.bank,Thread.setting,Thread.wave,hg]
  rw [hb,Echo.osc,Echo.radius,hg] at he
  simp only [zero_div,zero_mul,sub_zero] at he
  unfold surplus fraction
  linarith

theorem turn_exists :
    ∃ r ∈ Ioo (0:ℝ) 1, r^2 ≤ 1/128 ∧ wiggle r = 0 ∧
      MonotoneOn (fun t => raw 0 (4*wiggle t,t^2)) (Icc 0 r) := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp climbs
  obtain ⟨n,hn⟩ := exists_nat_gt ((max 128 δ⁻¹)/π)
  have hx := (div_lt_iff₀ pi_pos).mp hn
  have hi := (le_max_left _ _).trans_lt hx
  have hz := (le_max_right _ _).trans_lt hx
  let r := ((n:ℝ)*π)⁻¹
  have hp : 0 < (n:ℝ)*π := by linarith
  have hr : 0 < r := inv_pos.mpr hp
  have hb : r < 1/128 := by
    rw [one_div]
    exact inv_lt_inv₀ hp (by norm_num) |>.mpr hi
  have hl : r < δ := (inv_lt_comm₀ hp hδ).mpr hz
  have hsq : r^2 ≤ 1/128 := by nlinarith
  refine ⟨r,⟨hr,by linarith⟩,hsq,?_,?_⟩
  · simp [r,wiggle,sin_nat_mul_pi]
  have he (t : ℝ) (ht : t ∈ Ioo 0 r) :
      (fun x => 400 + surplus x) =ᶠ[𝓝 t] (fun x => raw 0 (4*wiggle x,x^2)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x h
    exact (slope_at h.1 ((pow_le_pow_left₀ h.1.le h.2.le 2).trans hsq)).symm
  have hc : Continuous (fun x => raw 0 (4*wiggle x,x^2)) := by
    have hg := (Thread.valid 99).smooth.continuous
    have hh : Thread.bank 99 = raw 0 := by
      funext p
      simp [Thread.bank,Thread.setting,Thread.wave,Thread.gain]
    rw [hh] at hg
    exact hg.comp ((continuous_const.mul wiggle_cont).prodMk (continuous_id'.pow 2))
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
  · rw [interior_Icc]
    intro x h
    have hi' := hd (show x ∈ Ioo 0 δ from ⟨h.1,h.2.trans hl⟩)
    exact ((hi'.1.const_add 400).congr_of_eventuallyEq (he x h).symm).differentiableWithinAt
  rw [interior_Icc]
  intro x h
  have hi' := hd (show x ∈ Ioo 0 δ from ⟨h.1,h.2.trans hl⟩)
  rw [← (he x h).deriv_eq,deriv_const_add]
  exact hi'.2.le

end Water.Track
