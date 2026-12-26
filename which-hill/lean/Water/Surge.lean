import Water.Harmonic

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

/-! Near the last visit to the middle, the path has to keep close
to one lateral coordinate. Show that the height must drop on a later pair
of visits, however the walker chooses that coordinate. -/

theorem later_rise {g : ℝ → ℝ} {s t w : ℝ} (h : Within g 400) (h₀ : g (-1) = 800)
    (hs : g s ≤ 400) (ha : -1 ≤ s) (hb : s ≤ t) (hc : t ≤ w) (hd : w ≤ 1) :
    g t ≤ g w := by
  let τ : ℕ → ℝ := fun i => match i with
    | 0 => -1
    | 1 => s
    | 2 => t
    | 3 => w
    | _ => 1
  have hm : Monotone τ := by
    apply monotone_nat_of_le_succ
    rintro (_|_|_|_|n)
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact le_rfl
  have he := h 4 τ hm rfl rfl
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,τ,h₀] at he
  linarith [le_max_left (800-g s) 0,le_max_right (g s-g t) 0,
    le_max_left (g t-g w) 0,le_max_right (g w-g 1) 0]

theorem faint (hy : y ∈ Ioc (0:ℝ) (1/128)) :
    400*S (y/2) ≤ 50*exp (-(4*y)⁻¹) := by
  have hp := hy.1
  have hx := hy.2
  have he : 2 - (y/2)⁻¹ ≤ -(4*y)⁻¹ - 8 := by field_simp;linarith
  have hh := (step_small (show y/2 ∈ Ioc (0:ℝ) (1/2) from ⟨by positivity,by linarith⟩)).2
  have hw : S (y/2) ≤ exp (-(4*y)⁻¹)/exp 8 :=
    hh.trans (by rw [← exp_sub];exact exp_le_exp.mpr he)
  linarith [mul_le_mul_of_nonneg_right (show 8 ≤ exp 8 by
    linarith [add_one_le_exp (8:ℝ)]) (smoothTransition.nonneg (y/2)),
    (le_div_iff₀ (exp_pos _)).mp hw]

theorem early_high (hy : y ∈ Ioc (0:ℝ) (1/128)) (hx : |x| ≤ 3/1024)
    (he : centre u y = 0) : 400+100*exp (-(4*y)⁻¹) ≤ bank u (x,y) := by
  have hp := hy.1
  have hm := hy.2
  have ha : 1/2 ≤ bump (x-centre u y) := by
    rw [he,sub_zero,bump,← step_half]
    apply smoothTransition.monotone
    have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at ht
    linarith
  have hb := ((step_small (show 4*y ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).1)
  have hh := mul_le_mul ((surplus ⟨hp,by linarith⟩).2.1) ha (by norm_num)
    (extra_nonneg (show y ∈ strip from ⟨by linarith,by linarith⟩))
  rw [bank,right_side _ _ hp.le,taper_full (show |x| ≤ 8/5 by linarith),one_mul,
      ground_right hp.le,row]
  linarith [faint hy]

theorem late_low (hu : 63/128 ≤ gain u) (hy : y ∈ Ioc (0:ℝ) (1/128)) (hx : |x| ≤ 3/1024)
    (he : centre u y = gain u/8) : bank u (x,y) ≤ 400+50*exp (-(4*y)⁻¹) := by
  have hp := hy.1
  have hm := hy.2
  have ha : bump (x-centre u y) ≤ exp (2-(1/8:ℝ)⁻¹) := by
    apply le_trans _ (step_small (show (1/8:ℝ) ∈ Ioc (0:ℝ) (1/2) by norm_num)).2
    apply smoothTransition.monotone
    rw [he]
    have hl : x-gain u/8 ≤ -(15/256) := by linarith [(abs_le.mp hx).2]
    nlinarith [sq_nonneg (x-gain u/8+15/256)]
  have hb := (step_small (show 4*y ∈ Ioc (0:ℝ) (1/2) from
    ⟨by positivity,by linarith⟩)).2
  have hh := mul_le_mul ((surplus ⟨hp,by linarith⟩).2.2.trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) ha (bump_bound _).1 (by positivity)
  rw [mul_assoc,← exp_add,show 2-(4*y)⁻¹+(2-(1/8:ℝ)⁻¹) = -(4*y)⁻¹-4 by ring,exp_sub] at hh
  have hE : 16 ≤ exp 4 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp (1:ℝ)]) 4
    rw [← exp_nat_mul] at ht
    norm_num at ht
    exact ht
  have hd := div_le_div_of_nonneg_left (exp_pos (-(4*y)⁻¹)).le (by norm_num : (0:ℝ)<16) hE
  rw [bank,right_side _ _ hp.le,taper_full (show |x| ≤ 8/5 by linarith),one_mul,
      ground_right hp.le,row]
  linarith [smoothTransition.nonneg (y/2)]


theorem short_phase (hu : 99 < u) (n : ℕ) :
    exp (-(4*station u (π/2) n)⁻¹) < 2*exp (-(4*station u (2*π) n)⁻¹) := by
  have hp : 0 < u := by linarith
  have he (x : ℝ) (h : 0 < x) :
      -(4*station u x n)⁻¹ = -(x+n*(2*π))/(4*u) := by
    rw [station];field_simp
  let a := -(2*π+n*(2*π))/(4*u)
  let b := -(π/2+n*(2*π))/(4*u)
  have hd : -(1/2) < a-b := by
    unfold a b
    rw [← sub_div,lt_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have ht : 1/2 < exp (a-b) := by linarith [add_one_le_exp (a-b)]
  rw [exp_sub,lt_div_iff₀ (exp_pos _)] at ht
  rw [he _ (by positivity),he _ (by positivity)]
  change exp b < 2*exp a
  linarith

theorem falling_pair (hu : 63/128 ≤ gain u) (hb : 0 < y) :
    ∃ a ∈ Ioc (0:ℝ) y, ∃ b ∈ Ioc (0:ℝ) y, a ≤ b ∧
      ∀ x z : ℝ, |x| ≤ 3/1024 → |z| ≤ 3/1024 →
        bank u (z,b) < bank u (x,a) := by
  have ht := large_pos (show 0 < gain u by linarith)
  have hp : 0 < u := by linarith
  obtain ⟨n,_,hn⟩ := late hp (lt_min hb (by norm_num : (0:ℝ) < 1/128))
  have ha := hn n le_rfl _ (by positivity : 0 < 2*π)
  have hc := hn n le_rfl _ (by positivity : 0 < π/2)
  have ha' := ha.2.trans (min_le_right _ _)
  have hc' := hc.2.trans (min_le_right _ _)
  refine ⟨_,⟨ha.1,ha.2.trans (min_le_left _ _)⟩,_,⟨hc.1,hc.2.trans (min_le_left _ _)⟩,
    Thread.descent hp (by positivity) (by linarith [pi_pos]),fun x z hx hz => ?_⟩
  have h₁ := pulse hp (by positivity : 0 < 2*π) ha'
  have h₂ := pulse hp (by positivity : 0 < π/2) hc'
  rw [sin_two_pi,mul_zero,zero_div] at h₁
  rw [sin_pi_div_two,mul_one] at h₂
  exact (late_low hu ⟨hc.1,hc'⟩ hz h₂).trans_lt
    (lt_of_lt_of_le (by linarith [short_phase ht n]) (early_high ⟨ha.1,ha'⟩ hx h₁))

end Water.Thread
