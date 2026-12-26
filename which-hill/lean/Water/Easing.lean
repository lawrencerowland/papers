import Water.Factor

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! The right scale of movement is transparent in v = y^(-1/6).
The phase is v³. Shorten the swing by a fraction of order v^(-2).
This leaves enough room to keep the derivative of the bump small
relative to its value, including next to the extremes. -/

def rowV (v : ℝ) := v⁻¹^6
def opening (B : ℝ → ℝ) (v : ℝ) := 1-(B v * sin (v^3))^2
def portion (B : ℝ → ℝ) (v : ℝ) := S (opening B v)
def broad (H : ℝ) := ∀ s ∈ Ioc (0:ℝ) 1, deriv S s * s^2 ≤ H^3/12 * S s

structure Margin (H v : ℝ) (B : ℝ → ℝ) : Prop where
  scale : 2 ≤ H
  late : H ≤ v
  start : 0 ≤ B v
  gap : B v ≤ 1-(H/v)^2
  diff : DifferentiableAt ℝ B v
  grows : 0 ≤ deriv B v

variable {H : ℝ} {B : ℝ → ℝ}

namespace Margin

variable (h : Margin H v B)
include h

theorem pos : 0 < H := by linarith [h.scale]
theorem enough : 2 ≤ v := h.scale.trans h.late
theorem vp : 0 < v := h.pos.trans_le h.late
theorem cap : B v ≤ 1 := h.gap.trans (sub_le_self _ (sq_nonneg _))

theorem wide : (H/v)^2 ≤ opening B v := by
  have hs : |B v * sin (v^3)| ≤ B v := by
    rw [abs_mul,abs_of_nonneg h.start]
    exact mul_le_of_le_one_right h.start (abs_sin_le_one _)
  have ht := mul_le_of_le_one_right (abs_nonneg (B v * sin (v^3))) (hs.trans h.cap)
  rw [← sq,sq_abs] at ht
  unfold opening
  linarith [h.gap]

theorem range : opening B v ∈ Ioc (0:ℝ) 1 :=
  ⟨(sq_pos_of_pos (div_pos h.pos h.vp)).trans_le h.wide,sub_le_self _ (sq_nonneg _)⟩

theorem by_cos : cos (v^3)^2 ≤ opening B v := by
  have hh := pow_le_pow_left₀ h.start h.cap 2
  rw [one_pow] at hh
  rw [opening,mul_pow]
  linarith [mul_le_of_le_one_left (sq_nonneg (sin (v^3))) hh,sin_sq_add_cos_sq (v^3)]

theorem room : H^3 * |cos (v^3)| ≤ v^3 * opening B v ^ 2 := by
  have hh := h.wide
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos h.vp)] at hh
  have hc := mul_le_mul_of_nonneg_left h.by_cos (sq_nonneg v)
  have ht : H * |cos (v^3)| ≤ v * opening B v := by
    have he := sq_nonneg (H - v*|cos (v^3)|)
    rw [sub_sq,mul_pow,sq_abs] at he
    apply le_of_mul_le_mul_left _ h.vp
    linarith
  have h₁ := h.pos
  have h₂ := mul_le_mul hh ht (by positivity) (mul_nonneg h.range.1.le (sq_nonneg _))
  linarith

theorem extra : Echo.q (rowV v) ≤ portion B v := by
  have hp := h.vp
  have hy : 0 < rowV v := by unfold rowV;positivity
  have hh : v⁻¹^2 ∈ Ioc (0:ℝ) (1/2) := by
    refine ⟨by positivity,?_⟩
    have hx := inv_anti₀ (by norm_num : (0:ℝ)<2) h.enough
    exact (pow_le_pow_left₀ (by positivity) hx 2).trans (by norm_num)
  have hi : v⁻¹^2 ≤ (H/v)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith [h.scale]) hp.le
  refine le_trans ?_ ((Thread.step_small hh).1.trans
    (smoothTransition.monotone (hi.trans h.wide)))
  rw [Echo.q_exp hy,exp_le_exp,neg_le_neg_iff]
  apply inv_anti₀ (by positivity)
  rw [rowV]
  field_simp
  have h₂ : 4 ≤ v^2 := by nlinarith [h.enough]
  nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg v)]

theorem change : DifferentiableAt ℝ (opening B) v ∧
    deriv (opening B) v ≤ 6*v^2 * |cos (v^3)| := by
  have hh := h.diff.hasDerivAt.fun_mul ((hasDerivAt_id' v).fun_pow 3).sin
  have ht := (hh.fun_pow 2).const_sub (1:ℝ)
  refine ⟨ht.differentiableAt,?_⟩
  unfold opening
  rw [ht.deriv]
  norm_num
  have hs : |sin (v^3) * cos (v^3)| ≤ |cos (v^3)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have hb : B v ^2 ≤ 1 := by nlinarith [h.start,h.cap]
  have hm := mul_le_of_le_one_left (abs_nonneg (sin (v^3) * cos (v^3))) hb
  have hr := (neg_le_abs _).trans (show |B v ^ 2 * (sin (v^3) * cos (v^3))| ≤ |cos (v^3)| by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact hm.trans hs)
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg v),
    mul_nonneg (mul_nonneg h.start h.grows) (sq_nonneg (sin (v^3)))]

theorem smooth_part : DifferentiableAt ℝ (portion B) v :=
  ((smoothTransition.contDiff (n := ⊤)).differentiable
    (by simp) (opening B v)).comp v h.change.1

theorem growth (hc : broad H) :
    deriv (portion B) v ≤ (v^5/2) * portion B v := by
  have hs : 0 ≤ deriv S (opening B v) := smoothTransition.monotone.deriv_nonneg
  have ht := (smoothTransition.contDiff (n := ⊤)).differentiable
    (by simp) (opening B v)
  change deriv (S ∘ opening B) v ≤ _
  rw [deriv_comp v ht h.change.1]
  refine (mul_le_mul_of_nonneg_left h.change.2 hs).trans ?_
  have hq := hc _ h.range
  have hp := h.vp
  have hi := h.pos
  have hh := mul_le_mul hq h.room (by positivity)
    (mul_nonneg (by positivity) (smoothTransition.nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < H^3 * opening B v ^ 2 by
    have := h.range.1;positivity)
  unfold portion
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg v)]

end Margin
end Water.Fare
