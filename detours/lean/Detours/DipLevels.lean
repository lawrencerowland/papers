import Detours.DipRidge
import Water.Steps

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Water.Thread (step_small step_half surplus step_twice)

variable {x y : ℝ} {w : ℝ → ℝ}

theorem ample (a : ℕ → ℝ) (hy : y ∈ Ioc (0:ℝ) (1/64)) :
    400 ≤ base (sway a) (0,y) := by
  have hw : S (2*y) ≤ bump (0-centre (sway a) y) := by
    apply smoothTransition.monotone
    have hh := pow_le_pow_left₀ (abs_nonneg _) (limit_swing a hy.2) 2
    rw [sq_abs] at hh
    unfold amplitude at hh
    nlinarith [hy.2]
  have hb := mul_le_mul (surplus hy).1 hw (smoothTransition.nonneg _)
    ((mul_nonneg (by norm_num) (smoothTransition.nonneg _)).trans (surplus hy).1)
  rw [base,right_side _ _ hy.1.le,taper_full (by norm_num : |(0:ℝ)| ≤ 8/5),one_mul,
    ground_right hy.1.le]
  unfold centre at hb
  linarith [step_twice hy]

theorem middle_rise (hy : y ∈ Ioc (0:ℝ) (1/128)) (hx : |x| ≤ 9/4096)
    (he : centre w y = 0) :
    400 + 100*exp (-(4*y)⁻¹) ≤ base w (x,y) := by
  have hp := hy.1
  have hm := hy.2
  have ha : 1/2 ≤ bump (x-centre w y) := by
    rw [he,sub_zero,bump,← step_half]
    apply smoothTransition.monotone
    have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at ht
    linarith
  have hb := (step_small (show 4*y ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).1
  have hh := mul_le_mul (surplus ⟨hp,by linarith⟩).2.1 ha (by norm_num)
    (extra_nonneg (show y ∈ strip from ⟨by linarith,by linarith⟩))
  have hd : 400*S (y/2) ≤ 50*exp (-(4*y)⁻¹) := by
    have hl : 2 - (y/2)⁻¹ ≤ -(4*y)⁻¹ - 8 := by field_simp;linarith
    have h' := (step_small (show y/2 ∈ Ioc (0:ℝ) (1/2) from ⟨by positivity,by linarith⟩)).2
    have hw : S (y/2) ≤ exp (-(4*y)⁻¹)/exp 8 :=
      h'.trans (by rw [← exp_sub];exact exp_le_exp.mpr hl)
    linarith [mul_le_mul_of_nonneg_right (show 8 ≤ exp 8 by
      linarith [add_one_le_exp (8:ℝ)]) (smoothTransition.nonneg (y/2)),
      (le_div_iff₀ (exp_pos _)).mp hw]
  rw [base,right_side _ _ hp.le,taper_full (show |x| ≤ 8/5 by linarith),one_mul,
      ground_right hp.le]
  unfold centre at hh
  linarith

theorem side_drop (hy : y ∈ Ioc (0:ℝ) (1/128)) (hx : |x| ≤ 7/4096)
    (he : |centre w y| = amplitude) :
    base w (x,y) ≤ 400 + 800*exp (-6-(4*y)⁻¹) := by
  have hp := hy.1
  have hm := hy.2
  have ha : bump (x-centre w y) ≤ exp (-8) := by
    have h : 61/1024 ≤ |x-centre w y| := by
      unfold amplitude at he
      linarith [abs_sub_abs_le_abs_sub (centre w y) x,abs_sub_comm x (centre w y)]
    have hu := (step_small (show (1/10:ℝ) ∈ Ioc (0:ℝ) (1/2) by norm_num)).2
    norm_num at hu
    apply le_trans _ hu
    apply smoothTransition.monotone
    have hh := pow_le_pow_left₀ (by norm_num) h 2
    rw [sq_abs] at hh
    linarith
  have hb := (step_small (show 4*y ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).2
  have hh := mul_le_mul ((surplus ⟨hp,by linarith⟩).2.2.trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) ha (bump_bound _).1 (by positivity)
  rw [mul_assoc,← exp_add,show 2-(4*y)⁻¹ + -8 = -6-(4*y)⁻¹ by ring] at hh
  rw [base,right_side _ _ hp.le,taper_full (show |x| ≤ 8/5 by linarith),one_mul,
      ground_right hp.le]
  unfold centre at hh
  linarith [smoothTransition.nonneg (y/2)]

end Descent
end Detours
