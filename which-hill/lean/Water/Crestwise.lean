import Water.Rows

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! If the limiting test passes at the centre line, the small
smooth remainder has the favourable sign. The proof includes equality. -/

theorem positive_bump (h : |x| < 1/16) : 0 < bump x := by
  have he := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at he
  exact smoothTransition.pos_of_pos (by linarith)

theorem bump_anti (h : |x| ≤ |y|) : bump y ≤ bump x := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at he
  exact smoothTransition.monotone (by linarith)

def main (u y : ℝ) := q y * osc u 0 (u/y)

theorem main_bound (u y : ℝ) : q y * bump (radius u) ≤ main u y := by
  refine mul_le_mul_of_nonneg_left (bump_anti ?_) (expNegInvGlue.nonneg _)
  rw [zero_sub,abs_neg,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem main_profile (hu : 0 < u) (hy : 0 < y) :
    main u y = profile u 0 (u/y) := by
  rw [main,q_exp hy,profile,show -(u/y)/(4*u) = -(4*y)⁻¹ by field_simp]

theorem main_diff (u : ℝ) (hy : 0 < y) : DifferentiableAt ℝ (main u) y := by
  have h := bump_smooth.differentiable (by simp)
  have hd := q_smooth.differentiable (by simp)
  unfold main osc
  fun_prop (disch := positivity)

theorem main_up (hu : 0 < u) (hh : Antitone (profile u 0)) (hy : 0 < y) :
    0 ≤ deriv (main u) y := by
  have hm : MonotoneOn (main u) (Ioi 0) := by
    intro x hx z hz hxz
    rw [main_profile hu hx,main_profile hu hz]
    exact hh (div_le_div_of_nonneg_left hu.le hx hxz)
  rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hy)]
  exact hm.derivWithin_nonneg

def trace (u y : ℝ) := main u y * crest y - q y ^ 2 * base y

theorem trace_height (hy : y ∈ Ioc (0:ℝ) (1/128)) :
    trace u y = bank u (0,y)-400 := by
  rw [Echo.height (by norm_num : |(0:ℝ)| ≤ 8/5) hy,trace,main]
  ring

theorem trace_up (hu : 0 < u) (ha : radius u < 1/16) (hh : Antitone (profile u 0)) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ deriv (trace u) y := by
  have hb := positive_bump ((abs_of_nonneg (radius_box u).1).trans_lt ha)
  have h₁ := crest_smooth.continuous.continuousAt (x := 0)
  have hc : 0 < bump (radius u)*deriv crest 0 - correction 0 := by
    rw [crest_at_zero.deriv,correction_zero,sub_zero]
    exact mul_pos hb (mul_pos (by norm_num) (den_pos _))
  have h₂ : Continuous (fun t => bump (radius u)*deriv crest t - correction t) :=
    (continuous_const.mul (crest_smooth.continuous_deriv (by simp))).sub correction_cont
  have hd : 0 < deriv crest 0 := by rw [crest_at_zero.deriv];exact mul_pos (by norm_num) (den_pos _)
  filter_upwards [self_mem_nhdsWithin,
    h₁.continuousWithinAt.eventually (lt_mem_nhds crest_pos),
    (h₂.continuousWithinAt (x := 0)).eventually (lt_mem_nhds hc),
    ((crest_smooth.continuous_deriv (by simp)).continuousWithinAt (x := 0)).eventually
      (lt_mem_nhds hd)] with y hy hz hz' hd'
  have hp : 0 < y := hy
  have he := ((main_diff u hp).hasDerivAt.fun_mul
    (crest_smooth.differentiable (by simp) y).hasDerivAt).fun_sub (cost_derivative y)
  change 0 < bump (radius u)*deriv crest y - correction y at hz'
  change 0 < crest y at hz
  change 0 < deriv crest y at hd'
  unfold trace
  rw [he.deriv]
  linarith [mul_nonneg (main_up hu hh hp) hz.le,
    mul_le_mul_of_nonneg_right (main_bound u y) hd'.le,mul_pos (q_pos hp) hz']


structure JoinAt (u r : ℝ) : Prop where
  bounds : r ∈ Ioo (0:ℝ) 1
  meets : centre u r = 0
  climbs : MonotoneOn (fun y => bank u (0,y)) (Icc 0 r)

theorem meets_crest (hu : 0 < u) (ha : radius u < 1/16) (hh : Antitone (profile u 0)) :
    ∃ r, JoinAt u r := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (trace_up hu ha hh)
  obtain ⟨N,_,hn⟩ := late hu (lt_min hδ (by norm_num : (0:ℝ)<1/128))
  let r := station u (2*π) N
  have hr : r ∈ Ioc (0:ℝ) (min δ (1/128)) := hn N le_rfl _ (by positivity)
  have hl := hr.2.trans (min_le_right _ _)
  refine ⟨r,⟨hr.1,by linarith⟩,?_,?_⟩
  · rw [pulse hu (by positivity : 0 < 2*π) hl,sin_two_pi,mul_zero,zero_div]
  have h : ContDiff ℝ ∞ (fun y => bank u (0,y)-400) :=
    ((Thread.smooth u).comp (show ContDiff ℝ ∞ (fun y : ℝ => ((0:ℝ),y)) by fun_prop)).sub
      contDiff_const
  have hm : MonotoneOn (fun y => bank u (0,y)-400) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.continuous.continuousOn
      (h.differentiable (by simp)).differentiableOn
    rw [interior_Icc]
    intro y hy
    have hv : trace u =ᶠ[𝓝 y] (fun z => bank u (0,z)-400) := by
      filter_upwards [Ioo_mem_nhds hy.1 (hy.2.trans_le hl)] with z hz
      exact trace_height ⟨hz.1,hz.2.le⟩
    rw [← hv.deriv_eq]
    exact hd ⟨hy.1,hy.2.trans_le (hr.2.trans (min_le_left _ _))⟩
  exact fun x hx y hy hxy => (sub_le_sub_iff_right (400:ℝ)).mp (hm hx hy hxy)

end Water.Echo
