import Water.Tiny

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses
open scoped ContDiff
open Probe
namespace Hills

/-! An explicit smooth disc for the lower examples. The rational formula
gives peaks at ±1/2, a pass of height 1/2 at 0, and boundary height 0. -/

def peak : ℂ := ((1/2:ℝ) : ℂ)
def den (x : ℝ) := 1 - x^2 + (1-4*x^2)^2
def base (z : ℂ) := (1 - z.re^2 - z.im^2) / den z.re
def coeff (z : ℂ) := (1-4*z.re^2)*(7-4*z.re^2) + (-9+32*z.re^2)*z.im^2

variable {z : ℂ} {x : ℝ}

@[simp] theorem peak_re : peak.re = 1/2 := rfl
@[simp] theorem peak_im : peak.im = 0 := rfl
@[simp] theorem peak_norm : ‖peak‖ = 1/2 := by norm_num [peak]

theorem peak_inside : peak ∈ inside ∧ -peak ∈ inside := by norm_num [inside]

theorem peak_ne : peak ≠ -peak := by
  intro he
  have hr := congrArg Complex.re he
  norm_num at hr

theorem den_pos (x : ℝ) : 0 < den x := by
  unfold den
  nlinarith [sq_nonneg (32*x^2-9)]

theorem norm_formula (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

@[simp] theorem base_zero : base 0 = 1/2 := by norm_num [base,den]

theorem base_smooth : ContDiff ℝ ∞ base := by
  have hu : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2) := Complex.reCLM.contDiff.pow 2
  have hv : ContDiff ℝ ∞ (fun z : ℂ => z.im ^ 2) := Complex.imCLM.contDiff.pow 2
  exact ((contDiff_const.sub hu).sub hv).div ((contDiff_const.sub hu).add
    ((contDiff_const.sub (contDiff_const.mul hu)).pow 2)) fun x => (den_pos x.re).ne'

theorem base_D (z v : ℂ) :
    fderiv ℝ base z v =
      2*z.re*coeff z / (den z.re)^2 * v.re - 2*z.im / den z.re * v.im := by
  have hu := (Complex.reCLM.hasFDerivAt (x := z)).pow 2
  have hv := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
  have hd : DifferentiableAt ℝ base z := base_smooth.differentiable (by norm_cast) z
  have hb := (hu.const_sub 1).add (((hu.const_mul 4).const_sub 1).pow 2)
  have hh := hd.hasFDerivAt.mul hb
  have hn := (hu.const_sub 1).sub hv
  have he : base * (fun z : ℂ => den z.re) = (fun z : ℂ => 1-z.re^2-z.im^2) := by
    funext x
    exact div_mul_cancel₀ _ (den_pos x.re).ne'
  have h1 := hh.fderiv
  rw [show ((fun z : ℂ => 1-Complex.reCLM z ^ 2) + (fun z => (1-4*Complex.reCLM z ^ 2)^2))
    = (fun z : ℂ => den z.re) from rfl,he] at h1
  have h2 : fderiv ℝ (fun z : ℂ => 1-z.re^2-z.im^2) z = _ := hn.fderiv
  rw [h2] at h1
  have hl := DFunLike.congr_fun h1 v
  norm_num [base,smul_eq_mul] at hl
  have hp := den_pos z.re
  field_simp at hl ⊢
  unfold den at hl
  unfold den coeff
  linarith only [hl]

theorem base_dx (z : ℂ) :
    fderiv ℝ base z 1 = 2*z.re*coeff z / (den z.re)^2 := by simp [base_D]

theorem base_dy (z : ℂ) :
    fderiv ℝ base z Complex.I = -(2*z.im / den z.re) := by simp [base_D]

theorem base_nonneg (hz : z ∈ disc) : 0 ≤ base z := by
  have hn : ‖z‖ ≤ 1 := by simpa [disc] using hz
  exact div_nonneg (by nlinarith [norm_formula z,norm_nonneg z]) (den_pos _).le

theorem base_boundary (hz : z ∈ sphere (0:ℂ) 1) : base z = 0 := by
  have hn : ‖z‖ = 1 := by simpa using hz
  rw [base,show 1-z.re^2-z.im^2 = 0 by nlinarith [norm_formula z],zero_div]

theorem base_peaks (z : ℂ) : base z ≤ 1 ∧ (base z = 1 ↔ z = peak ∨ z = -peak) := by
  have hp := den_pos z.re
  rw [base,div_le_iff₀ hp,div_eq_iff hp.ne',one_mul]
  unfold den
  refine ⟨by nlinarith [sq_nonneg z.im,sq_nonneg (1-4*z.re^2)],?_⟩
  constructor
  · intro he
    have hz : z.im = 0 := by nlinarith [sq_nonneg (1-4*z.re^2)]
    have hx : 1-4*z.re^2 = 0 := by nlinarith
    have ha : (z.re-1/2)*(z.re+1/2) = 0 := by nlinarith
    rcases mul_eq_zero.mp ha with h|h
    · exact Or.inl (Complex.ext (sub_eq_zero.mp h) hz)
    exact Or.inr (Complex.ext (by rw [Complex.neg_re,peak_re]; linarith)
      (by simp [hz]))
  rintro (rfl|rfl) <;> norm_num

theorem small_den (hz : ‖z‖ ≤ 1/32) :
    1 ≤ den z.re ∧ den z.re ≤ 2 ∧ 2 ≤ coeff z := by
  have hx : z.re^2 ≤ 1/1024 := by nlinarith [norm_formula z,norm_nonneg z,sq_nonneg z.im]
  have hy : z.im^2 ≤ 1/1024 := by nlinarith [norm_formula z,norm_nonneg z,sq_nonneg z.re]
  unfold den coeff
  have hu := sq_nonneg z.re
  have hv := sq_nonneg z.im
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg (z.re^2)]
  · nlinarith [mul_le_mul_of_nonneg_left hx hu]
  nlinarith [sq_nonneg (z.re^2),mul_nonneg hu hv]

theorem base_near (hz : ‖z‖ ≤ 1/32) : |base z - 1/2| ≤ 4*‖z‖^2 := by
  have hp := den_pos z.re
  have hd := (small_den hz).1
  have hx : z.re^2 ≤ 1/1024 := by nlinarith [norm_formula z,norm_nonneg z,sq_nonneg z.im]
  have he : base z - 1/2 = (7*z.re^2-16*z.re^4-2*z.im^2)/(2*den z.re) := by
    rw [base]; field_simp
    unfold den
    ring
  rw [he,abs_div,abs_of_pos (mul_pos (by norm_num) hp),div_le_iff₀ (by positivity)]
  apply le_trans (b := 8*‖z‖^2)
  · rw [abs_le,norm_formula]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg z.re),
      sq_nonneg (z.re^2),sq_nonneg z.im,sq_nonneg z.re]
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖z‖)]

theorem base_rise (hx : |x| ≤ 1/2) : 1/2 + x^2 ≤ base (x:ℂ) := by
  have hu : x^2 ≤ 1/4 := by
    have hl := sq_le_sq.mpr (hx.trans (le_abs_self _))
    norm_num at hl
    linarith
  rw [base,Complex.ofReal_re,Complex.ofReal_im,le_div_iff₀ (den_pos _)]
  unfold den
  have h0 := sq_nonneg x
  have h1 := mul_le_mul_of_nonneg_left hu h0
  have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg (x^2))
  nlinarith

theorem base_vertical (h : z.re = 0) : base z = 1/2 - ‖z‖^2/2 := by
  rw [base,norm_formula,h]
  unfold den
  ring

theorem base_gradient (hz : ‖z‖ ≤ 1/32) : ‖z‖/2 ≤ ‖fderiv ℝ base z‖ := by
  obtain ⟨h1,h2,h3⟩ := small_den hz
  have hp := den_pos z.re
  have hx := (fderiv ℝ base z).le_opNorm (1:ℂ)
  have hy := (fderiv ℝ base z).le_opNorm Complex.I
  rw [norm_one,mul_one,base_dx,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (show 0 < coeff z by linarith),
    abs_of_pos (by positivity : 0 < (den z.re)^2)] at hx
  rw [Complex.norm_I,mul_one,base_dy,Real.norm_eq_abs,abs_neg,abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hp] at hy
  have hxx : |z.re| ≤ ‖fderiv ℝ base z‖ := by
    apply le_trans _ hx
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show den z.re ^ 2 ≤ 4 by nlinarith) (abs_nonneg z.re),
      mul_le_mul_of_nonneg_left h3 (abs_nonneg z.re)]
  have hyy : |z.im| ≤ ‖fderiv ℝ base z‖ := by
    apply le_trans _ hy
    rw [le_div_iff₀ hp]
    nlinarith [abs_nonneg z.im]
  have hsum : ‖z‖ ≤ |z.re| + |z.im| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_formula,add_sq,sq_abs,sq_abs]
    linarith [mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]
  linarith

theorem base_critical (hz : z ∈ disc) :
    fderiv ℝ base z = 0 ↔ z = 0 ∨ z = peak ∨ z = -peak := by
  constructor
  · intro hd
    have hp := den_pos z.re
    have hx := base_dx z
    have hy := base_dy z
    rw [hd,ContinuousLinearMap.zero_apply,eq_comm,div_eq_zero_iff] at hx
    rw [hd,ContinuousLinearMap.zero_apply,eq_comm,neg_eq_zero,div_eq_zero_iff] at hy
    have hi : z.im = 0 := by linarith [hy.resolve_right hp.ne']
    have hu : z.re^2 ≤ 1 := by
      have h1 : ‖z‖ ≤ 1 := by simpa [disc] using hz
      nlinarith [norm_formula z,norm_nonneg z,sq_nonneg z.im]
    have hx' := hx.resolve_right (pow_ne_zero 2 hp.ne')
    rw [coeff,hi] at hx'
    have he : z.re*((z.re-1/2)*(z.re+1/2))*(7-4*z.re^2) = 0 := by linarith
    have hfactor := (mul_eq_zero.mp he).resolve_right (by linarith)
    rcases mul_eq_zero.mp hfactor with h|h
    · exact Or.inl (Complex.ext h hi)
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inr (Or.inl (Complex.ext (sub_eq_zero.mp h) hi))
    exact Or.inr (Or.inr (Complex.ext (by rw [Complex.neg_re,peak_re]; linarith) (by simp [hi])))
  rintro (rfl|rfl|rfl) <;> apply ContinuousLinearMap.ext <;> intro v <;>
    norm_num [base_D,coeff]

end Hills
end Water
