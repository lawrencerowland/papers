import Water.Quadrant

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! Divide out the rapidly vanishing factor. The remaining two
coefficients extend smoothly across zero. This permits a test including
equality, where a leading-order estimate alone would not decide it. -/

def radius (u : ℝ) := gain u/8
def osc (u c t : ℝ) := bump (c-radius u*sin t)
def profile (u c t : ℝ) := exp (-t/(4*u)) * osc u c t
def den (y : ℝ) := (expNegInvGlue y + expNegInvGlue (1-y))⁻¹
def q (y : ℝ) := expNegInvGlue (4*y)
def base (y : ℝ) := 400*q y^6 * den (y/2)
def crest (y : ℝ) := 300*den (4*y) + 100*q y^3 * den y + q y*base y
def correction (y : ℝ) := 2*deriv q y*base y + q y*deriv base y

theorem radius_box (u : ℝ) : 0 ≤ radius u ∧ radius u ≤ 1/8 :=
  ⟨div_nonneg (gain_bound _).1 (by norm_num),div_le_div_of_nonneg_right
    (gain_bound _).2 (by norm_num)⟩

theorem radius_mono : Monotone radius :=
  fun _ _ h => div_le_div_of_nonneg_right
    (smoothTransition.monotone (by linarith)) (by norm_num)

theorem radius_smooth : ContDiff ℝ ∞ radius := by unfold radius gain; fun_prop
theorem bump_smooth : ContDiff ℝ ∞ bump := by unfold bump;fun_prop
theorem den_smooth : ContDiff ℝ ∞ den := by
  unfold den
  exact (show ContDiff ℝ ∞ (fun y => expNegInvGlue y + expNegInvGlue (1-y)) by
    fun_prop).inv (fun y => (smoothTransition.pos_denom y).ne')
theorem q_smooth : ContDiff ℝ ∞ q := by unfold q;fun_prop
theorem base_smooth : ContDiff ℝ ∞ base := by
  have hq := q_smooth
  have hd := den_smooth
  unfold base
  fun_prop
theorem crest_smooth : ContDiff ℝ ∞ crest := by
  have hq := q_smooth
  have hd := den_smooth
  have hb := base_smooth
  unfold crest
  fun_prop

@[simp] theorem q_zero : q 0 = 0 := by simp [q]
theorem q_pos (h : 0 < y) : 0 < q y := expNegInvGlue.pos_of_pos (by positivity)
theorem q_exp (h : 0 < y) : q y = exp (-(4*y)⁻¹) :=
  if_neg (not_le.mpr (show 0 < 4*y by positivity))

@[simp] theorem base_zero : base 0 = 0 := by simp [base]
@[simp] theorem correction_zero : correction 0 = 0 := by simp [correction]
@[simp] theorem crest_zero : crest 0 = 300*den 0 := by simp [crest]
theorem den_pos (y : ℝ) : 0 < den y := inv_pos.mpr (smoothTransition.pos_denom _)
theorem crest_pos : 0 < crest 0 := by rw [crest_zero];exact mul_pos (by norm_num) (den_pos _)

theorem q_powers (hy : 0 < y) : expNegInvGlue y = q y^4 ∧ expNegInvGlue (y/2) = q y^8 := by
  rw [q_exp hy,← exp_nat_mul,← exp_nat_mul]
  simp only [expNegInvGlue,if_neg (not_le.mpr hy),if_neg
    (not_le.mpr (show 0 < y/2 by positivity)),exp_eq_exp]
  norm_num
  constructor <;> field_simp
  ring

theorem height (hx : |x| ≤ 8/5) (hy : y ∈ Ioc (0:ℝ) (1/128)) :
    bank u (x,y)-400 = q y * (crest y * osc u x (u/y) - q y * base y) := by
  have hp := hy.1
  have hs : centre u y = radius u*sin (u/y) := by
    rw [centre_near _ hy.2,wave,radius,div_eq_mul_inv u y];ring
  have ht (z : ℝ) : S z = expNegInvGlue z * den z := by
    rw [smoothTransition,div_eq_mul_inv,den]
  rw [bank,right_side _ _ hp.le,taper_full hx,one_mul,ground_right hp.le,Thread.row,hs,
    extra,smoothTransition.zero_of_nonpos (by linarith [hy.2] : y-1 ≤ 0),
    ht,ht,ht,(q_powers hp).1,(q_powers hp).2]
  unfold crest base osc q
  ring


theorem den_at_zero : HasDerivAt den (den 0) 0 := by
  have h := (glue_deriv 0).fun_add ((glue_deriv (1-0)).comp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_sub 1))
  have he := h.fun_inv (smoothTransition.pos_denom 0).ne'
  unfold den
  convert he using 1
  simp only [Function.comp_apply,sub_zero,zero_add,zero_mul,inv_zero,
    expNegInvGlue.zero,zero_pow (by decide : 2 ≠ 0),inv_one,one_pow]
  have ht := expNegInvGlue.pos_of_pos zero_lt_one
  field_simp

theorem crest_at_zero : HasDerivAt crest (1200*den 0) 0 := by
  have h : HasDerivAt (fun z : ℝ => 4*z) 4 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 4
  have hd : HasDerivAt den (den 0) (4*0) := by simpa using den_at_zero
  have he := (hd.comp 0 h).const_mul 300
  have hq := (q_smooth.differentiable (by simp) 0).hasDerivAt
  have hb := (base_smooth.differentiable (by simp) 0).hasDerivAt
  have hh := ((hq.fun_pow 3).const_mul 100).fun_mul den_at_zero
  convert (he.fun_add hh).fun_add (hq.fun_mul hb) using 1
  simp
  ring

theorem correction_cont : Continuous correction := by
  exact ((continuous_const.mul (q_smooth.continuous_deriv (by simp))).mul
    base_smooth.continuous).add (q_smooth.continuous.mul
      (base_smooth.continuous_deriv (by simp)))

theorem cost_derivative (y : ℝ) :
    HasDerivAt (fun t => q t ^ 2 * base t) (q y * correction y) y := by
  have hq := (q_smooth.differentiable (by simp) y).hasDerivAt
  have hb := (base_smooth.differentiable (by simp) y).hasDerivAt
  convert (hq.fun_pow 2).fun_mul hb using 1
  simp [correction]
  ring

end Water.Echo
