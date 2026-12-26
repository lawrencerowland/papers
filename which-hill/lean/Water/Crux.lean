import Water.Tally

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open Thread (step_small tiny_in)

/-! A budget-exact walk cannot take the short cut near x = 0.
At an east extreme its surplus would be smaller than at the preceding
central row. All distances and allowances below are in the raw chart. -/

def due (n : ℕ) := (1/1024:ℝ)/(↑(n+1:ℕ):ℝ)

theorem due_pos (n : ℕ) : 0 < due n := by unfold due;positivity
theorem due_le (n : ℕ) : due n ≤ 1/1024 := by
  apply div_le_self (by norm_num : (0:ℝ) ≤ 1/1024)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem charge (n : ℕ) : (32*due n)⁻¹ = 32*(n+1:ℝ) := by
  unfold due
  push_cast
  field_simp
  ring

theorem scale (t : ℝ) (n : ℕ) : (4*atTurn t n)⁻¹ = (t+n*(2*π))^2/4 := by
  rw [atTurn,mul_inv,← inv_pow,inv_inv]
  ring

theorem penalty (n : ℕ) :
    2-(4*eastRow n)⁻¹ + (2-(32*due n)⁻¹) ≤ -(4*midRow n)⁻¹ - 16 := by
  rw [eastRow,midRow,scale,scale,charge]
  have hp : π^2 ≤ 16 := by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) n)
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem mid_high {n : ℕ} (hy : midRow n ∈ shallow) (hx : |x| ≤ 3/1024) :
    400+100*exp (-(4*midRow n)⁻¹) ≤ bank 98 (x,midRow n) := by
  have he : centre 98 (midRow n) = 0 := by
    rw [midRow,read_turn le_rfl Real.pi_pos.le hy,sin_pi,mul_zero,zero_div]
  have hf : Thread.centre 99 (midRow n) = 0 := by
    rw [Thread.centre_near _ hy.2,Thread.wave,Thread.gain,sub_self]
    simp
  have ht := Thread.early_high hy hx hf
  rw [Thread.formula,hf] at ht
  rw [formula,he]
  exact ht

theorem east_low {n : ℕ} (hy : eastRow n ∈ shallow) (hx : |x| ≤ due n) :
    bank 98 (x,eastRow n) ≤ 400+50*exp (-(4*midRow n)⁻¹) := by
  have he : centre 98 (eastRow n) = 1/16 := by
    rw [eastRow,read_turn le_rfl (by positivity) hy,bonus_off le_rfl,
      zero_mul,add_zero,sin_pi_div_two,mul_one]
  have ha : bump (x-centre 98 (eastRow n)) ≤ exp (2-(32*due n)⁻¹) := by
    apply le_trans _ (step_small (show 32*due n ∈ Ioc (0:ℝ) (1/2)
      from ⟨mul_pos (by norm_num) (due_pos n),by linarith [due_le n]⟩)).2
    apply smoothTransition.monotone
    rw [he]
    nlinarith [sq_nonneg x,(abs_le.mp hx).2]
  have hp := hy.1
  have hm := hy.2
  have hb := (step_small (show 4*eastRow n ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).2
  have hh := mul_le_mul ((Thread.surplus ⟨hp,by linarith⟩).2.2.trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) ha (bump_bound _).1 (by positivity)
  rw [mul_assoc,← exp_add] at hh
  have ht := (exp_le_exp.mpr (penalty n))
  rw [exp_sub] at ht
  have hE : 16 ≤ exp 16 := by linarith [add_one_le_exp (16:ℝ)]
  have hd := div_le_div_of_nonneg_left (exp_pos (-(4*midRow n)⁻¹)).le
    (by norm_num : (0:ℝ)<16) hE
  have hv := hh.trans (mul_le_mul_of_nonneg_left (ht.trans hd) (by norm_num))
  rw [bank,right_side _ _ hp.le,taper_full (show |x| ≤ 8/5 by linarith [due_le n]),one_mul,
      ground_right hp.le,row]
  linarith [smoothTransition.nonneg (eastRow n/2)]

end Water.RootRidge
