import Water.Corner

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


variable {N : ℝ} {n : ℕ}

theorem at_least (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3)
    (hy : shoulder N n ∈ shallow) :
    400 * S (shoulder N n/2) ≤ 50 * mark N n := by
  have hp := hy.1
  have hh := hy.2
  have he := (Thread.step_small (show shoulder N n / 2 ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).2
  have ht : 2 - (shoulder N n / 2)⁻¹ ≤ -(4*shoulder N n)⁻¹ -16*N^2-8 := by
    rw [show (shoulder N n / 2)⁻¹ = 8*(4*shoulder N n)⁻¹ by field_simp;norm_num]
    linarith [(powers h).1,(powers h).2.2,(exponents h hn hu).1]
  have hm := he.trans (exp_le_exp.mpr ht)
  rw [exp_sub] at hm
  have hk : 8 ≤ exp 8 := by linarith [add_one_le_exp (8:ℝ)]
  have hd := div_le_div_of_nonneg_left (exp_pos (-(4*shoulder N n)⁻¹ -16*N^2)).le
    (by norm_num : (0:ℝ)<8) hk
  exact (mul_le_mul_of_nonneg_left (hm.trans hd) (by norm_num : (0:ℝ) ≤ 400)).trans_eq
    (by unfold mark;ring)

theorem high (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3)
    (hy : shoulder N n ∈ shallow) (hu' : 98 ≤ u) (hx : |x| ≤ 2*toll N) :
    400+200 * mark N n ≤ bank u (x,shoulder N n) := by
  have hp := hy.1
  have hh := hy.2
  have he := (Thread.step_small (show 4*shoulder N n ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).1
  have ha := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 300)).trans
    (Thread.surplus ⟨hp,by linarith⟩).2.1
  have ht := mul_le_mul ha (reserve hu' h hy hx) (by positivity)
    ((show 0 ≤ 300*exp (-(4*shoulder N n)⁻¹) by positivity).trans ha)
  rw [mul_assoc,← exp_add,neg_mul,← sub_eq_add_neg] at ht
  change 300 * mark N n ≤ _ at ht
  rw [bank,right_side _ _ hp.le,taper_full (show |x| ≤ 8/5 by linarith [(toll_range h).2]),
      one_mul,ground_right hp.le,RootRidge.row]
  have hpos : 0 < mark N n := exp_pos _
  linarith [at_least h hn hu hy]

theorem low (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3)
    (hy : eastRow n ∈ shallow) (hu' : 98 ≤ u) (hc : 1-gain u ≤ toll N)
    (hx : |x| ≤ 2*toll N) : bank u (x,eastRow n) ≤ 400+50 * mark N n := by
  have hp := hy.1
  have hm := hy.2
  have hb := (Thread.step_small (show 4*eastRow n ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).2
  have hh := mul_le_mul ((Thread.surplus ⟨hp,by linarith⟩).2.2.trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (loses hu' h hy hc hx)
    (bump_bound _).1 (by positivity)
  rw [mul_assoc,← exp_add] at hh
  have he : 2-(4*eastRow n)⁻¹+(2-128*N^2) ≤ -(4*shoulder N n)⁻¹-16*N^2-16 := by
    linarith [(powers h).1,(exponents h hn hu).2.2]
  have ht := exp_le_exp.mpr he
  rw [exp_sub] at ht
  have hE : 16 ≤ exp 16 := by linarith [add_one_le_exp (16:ℝ)]
  have hd := div_le_div_of_nonneg_left (exp_pos (-(4*shoulder N n)⁻¹-16*N^2)).le
    (by norm_num : (0:ℝ)<16) hE
  have hv := hh.trans (mul_le_mul_of_nonneg_left (ht.trans hd) (by norm_num))
  rw [bank,right_side _ _ hp.le,taper_full (show |x| ≤ 8/5 by linarith [(toll_range h).2]),
      one_mul,ground_right hp.le,RootRidge.row]
  unfold mark
  linarith [smoothTransition.nonneg (eastRow n/2)]

end Water.Fare
