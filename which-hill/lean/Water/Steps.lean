import Water.Fibre

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

/-! Estimates for the smooth cutoff. The constants below are
deliberately coarse so the distinction at the limiting width is visible. -/

theorem step_half : S (1/2) = 1/2 := by
  have h := step_flip (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  linarith

theorem step_small (h : y ∈ Ioc (0:ℝ) (1/2)) :
    exp (-y⁻¹) ≤ S y ∧ S y ≤ exp (2-y⁻¹) := by
  have ht (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) : exp (-z⁻¹) ≤ 1/2 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp z⁻¹,(le_inv_comm₀ one_pos hz).mpr (by simpa)]
  have hp : 0 < 1-y := by linarith [h.2]
  have hd : 0 < exp (-y⁻¹) + exp (-(1-y)⁻¹) := by positivity
  have hx : (1-y)⁻¹ ≤ 2 := (inv_le_comm₀ hp (by norm_num)).mpr (by linarith [h.2])
  simp only [smoothTransition,expNegInvGlue,not_le.mpr h.1,not_le.mpr hp,if_false]
  constructor
  · rw [le_div_iff₀ hd]
    apply mul_le_of_le_one_right (exp_pos _).le
    linarith [ht _ h.1 (by linarith [h.2]),ht _ hp (by linarith [h.1])]
  rw [div_le_iff₀ hd]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le)
    (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith

theorem step_twice (hy : y ∈ Ioc (0:ℝ) (1/64)) :
    S (y/2) ≤ S y * S (2*y) := by
  have p := hy.1
  have q := hy.2
  refine (step_small ⟨by positivity,(by linarith : y/2 ≤ 1/2)⟩).2.trans
    (le_trans ?_ (mul_le_mul (step_small ⟨p,by linarith⟩).1
      (step_small ⟨by positivity,(by linarith : 2*y ≤ 1/2)⟩).1 (exp_pos _).le
        (smoothTransition.nonneg _)))
  rw [← exp_add,exp_le_exp]
  field_simp
  linarith

theorem step_gap (hy : y ∈ Ioc (0:ℝ) (1/64)) :
    2 * S (y/8) < S (y/2) := by
  have p := hy.1
  have q := hy.2
  apply lt_of_lt_of_le _ (step_small ⟨by positivity,(by linarith : y/2 ≤ 1/2)⟩).1
  refine lt_of_le_of_lt (mul_le_mul (show 2 ≤ exp 1 by linarith [add_one_le_exp (1:ℝ)])
    (step_small ⟨by positivity,(by linarith : y/8 ≤ 1/2)⟩).2
    (smoothTransition.nonneg _) (exp_pos _).le) ?_
  rw [← exp_add,exp_lt_exp]
  field_simp
  linarith

theorem surplus (hy : y ∈ Ioc (0:ℝ) (1/64)) :
    400*S y ≤ extra y ∧ 300*S (4*y) ≤ extra y ∧ extra y ≤ 800*S (4*y) := by
  have p := hy.1
  rw [extra,smoothTransition.zero_of_nonpos (show y-1 ≤ 0 by linarith [hy.2])]
  have h₁ := smoothTransition.monotone (by linarith : y/2 ≤ 4*y)
  have h₂ := smoothTransition.monotone (by linarith : y ≤ 4*y)
  have h₃ := smoothTransition.nonneg y
  have h₄ := smoothTransition.nonneg (y/2)
  exact ⟨by linarith,by linarith,by linarith⟩


theorem step_band (hy : y ∈ Ioc (0:ℝ) (1/64)) (hd : |x-centre u y| ≤ 1/16-4*y) :
    400 ≤ bank u (x,y) := by
  have hpos := hy.1
  have hd' : |x| ≤ 8/5 := by
    have he : |centre u y| ≤ 1 := (row _ _).symm ▸ east_bdd _ _
    linarith [abs_sub_abs_le_abs_sub x (centre u y)]
  have hw : S (2*y) ≤ bump (x-centre u y) := by
    apply smoothTransition.monotone
    have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hh
    nlinarith [mul_le_mul_of_nonneg_right hy.2 hpos.le]
  rw [bank,right_side _ _ hy.1.le,taper_full hd',one_mul,ground_right hy.1.le,row]
  linarith [step_twice hy,mul_le_mul (surplus hy).1 hw
    (smoothTransition.nonneg (2*y)) ((mul_nonneg (by norm_num) (smoothTransition.nonneg _)).trans
        (surplus hy).1)]

theorem shoulder (hy : y ∈ Ioc (0:ℝ) (1/64)) (hh : 400 ≤ bank u (x,y)) :
    |x-centre u y| < 1/16-y/256 := by
  have hp := hy.1
  have hs : 400*S (y/2) ≤ extra y * bump (x-centre u y) := by
    have ht := trap (u := setting u y) ⟨hp,by linarith [hy.2]⟩ hh
    have hb := taper_full (show |x| ≤ 8/5 by
      linarith [east_bdd (setting u y) y,abs_sub_abs_le_abs_sub x (east (setting u y) y)])
    rw [bank,right_side _ _ hp.le,hb,
      one_mul,ground_right hp.le,row] at hh
    linarith
  by_contra! hn
  have he : bump (x-centre u y) ≤ S (y/8) := by
    apply smoothTransition.monotone
    have hh := pow_le_pow_left₀ (show 0 ≤ 1/16-y/256 by linarith [hy.2]) hn 2
    rw [sq_abs] at hh
    nlinarith [sq_nonneg y]
  have hu : extra y ≤ 800 := by linarith [(surplus hy).2.2,smoothTransition.le_one (4*y)]
  linarith [step_gap hy, mul_le_mul hu he (bump_bound _).1 (by norm_num)]

end Water.Thread
