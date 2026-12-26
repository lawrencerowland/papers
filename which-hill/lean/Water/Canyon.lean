import Water.Reach

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

variable {u v x y z : ℝ}

theorem west_in (y : ℝ) : west y ∈ strip := by
  have h := abs_le.mp (west_bdd y)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem east_in (u y : ℝ) : east u y ∈ strip := by
  have h := abs_le.mp (east_bdd u y)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem factor_le (x y : ℝ) : factor x y ≤ 1 := by
  unfold factor
  have := smoothTransition.nonneg (-y)
  exact sub_le_self _ (by positivity)

theorem factor_ge (hx : x ∈ strip) (y : ℝ) : 71/80 ≤ factor x y := by
  have he := cross_factor hx (west_bdd y)
  unfold factor
  linarith [mul_le_of_le_one_left (sq_nonneg (x-west y)) (smoothTransition.le_one (-y))]

theorem taper_pos (hx : x ∈ Ioo (-2:ℝ) 2) : 0 < taper x :=
  smoothTransition.pos_of_pos (by nlinarith [hx.1,hx.2])

theorem bump_bound (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

@[simp] theorem bump_top : bump 0 = 1 := by simp [bump]
theorem bump_in (h : bump x ≠ 0) : |x| < 1/16 := by
  have hp := lt_of_not_ge fun he => h (smoothTransition.zero_of_nonpos he)
  by_contra! hn
  nlinarith [sq_abs x]

theorem taper_at (hp : |y| ≤ 1) (h : bump (x-y) ≠ 0) : taper x = 1 := by
  apply taper_full
  linarith [bump_in h,abs_sub_abs_le_abs_sub x y]

theorem bump_up (h : bump (x-z) ≠ 0) (hn : x ≠ z) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    bump (x-z) < bump ((1-t)*x+t*z-z) := by
  have he : 0 < 1-256*(x-z)^2 := lt_of_not_ge fun hm =>
    h (smoothTransition.zero_of_nonpos hm)
  have hu : ((1-t)*x+t*z-z)^2 < (x-z)^2 := by
    rw [show (1-t)*x+t*z-z = (1-t)*(x-z) by ring,mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by nlinarith [ht.1,ht.2])
  exact step_strict ⟨he.le,by nlinarith⟩ ⟨by linarith,by nlinarith⟩ (by linarith)

theorem left_side (u x : ℝ) (hy : y ≤ 0) :
    raw u (x,y) = taper x * (level y*factor x y) := by
  simp [raw,level,extra_off hy]

theorem right_side (u x : ℝ) (hy : 0 ≤ y) :
    raw u (x,y) = taper x * (foot y+extra y*bump (x-east u y)) := by
  simp [raw,factor,smoothTransition.zero_of_nonpos (neg_nonpos.mpr hy)]

theorem west_top (u : ℝ) (hy : y ≤ 0) : raw u (west y,y) = level y := by
  rw [left_side _ _ hy,taper_full ((west_bdd y).trans (by norm_num))]
  simp [factor]

theorem east_top (u : ℝ) (hy : 0 ≤ y) : raw u (east u y,y) = level y := by
  rw [right_side _ _ hy,taper_full ((east_bdd u y).trans (by norm_num))]
  simp [level]

theorem below (u x : ℝ) (hy : y ∈ strip) : raw u (x,y) ≤ level y := by
  unfold raw level
  have hf := foot_nonneg hy
  have ha := extra_nonneg hy
  have hl := mul_le_of_le_one_right hf (factor_le x y)
  have hc := mul_le_of_le_one_right ha (bump_bound (x-east u y)).2
  exact (mul_le_mul_of_nonneg_left (add_le_add hl hc) (taper_nonneg x)).trans
    (mul_le_of_le_one_left (add_nonneg hf ha) (smoothTransition.le_one _))

theorem pos (u : ℝ) (hi : (x,y) ∈ Sard.inner) : 0 < raw u (x,y) := by
  have hx : x ∈ Ioo (-2:ℝ) 2 := hi.1
  have hy : y ∈ Ioo (-2:ℝ) 2 := hi.2
  exact mul_pos (taper_pos hx) (add_pos_of_pos_of_nonneg
    (mul_pos (foot_pos hy) (by linarith [factor_ge (Ioo_subset_Icc_self hx) y] : 0 < factor x y))
    (mul_nonneg (extra_nonneg (Ioo_subset_Icc_self hy)) (bump_bound _).1))

theorem rim (u : ℝ) (hz : (x,y) ∈ frame) (he : (x,y) ∉ Sard.inner) : raw u (x,y) = 0 := by
  have hw {t : ℝ} (ht : t^2=4) : taper t = 0 :=
    smoothTransition.zero_of_nonpos (by rw [ht];norm_num)
  rw [← square_eq] at hz
  rcases hz.1.1.eq_or_lt with h|h
  · change -2 = x at h; subst x; simp [raw,hw (t := -2) (by norm_num)]
  rcases hz.1.2.eq_or_lt with h'|h'
  · change x = 2 at h'; subst x; simp [raw,hw (t := 2) (by norm_num)]
  rcases hz.2.1.eq_or_lt with i|i
  · change -2 = y at i;subst y
    rw [left_side _ _ (by norm_num),left_edge,zero_mul,mul_zero]
  rcases hz.2.2.eq_or_lt with i'|i'
  · change y = 2 at i';subst y
    have ha := right_edge
    rw [level,base_end,zero_add] at ha
    rw [right_side _ _ (by norm_num),base_end,ha,zero_mul,zero_add,mul_zero]
  exact (he ⟨⟨h,h'⟩,i,i'⟩).elim

end Water.Last
