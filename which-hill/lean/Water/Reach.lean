import Water.Wind

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

variable {u v x y z : ℝ}

theorem west_bdd (y : ℝ) : |west y| ≤ 1 := by
  rw [west,abs_neg,abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

theorem east_small (u : ℝ) (hy : y ≤ 1/2) : |east u y| ≤ 1/8 := by
  have h : 0 ≤ 1-S (128*y-1) := sub_nonneg.mpr (smoothTransition.le_one _)
  rw [east,smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith),zero_add,
    abs_div,abs_mul,abs_of_nonneg h,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  gcongr
  exact mul_le_one₀ (by linarith [smoothTransition.nonneg (128*y-1)]) (abs_nonneg _)
    (abs_sin_le_one _)

theorem east_fixed (u : ℝ) (hy : 1/64 ≤ y) : east u y = S (2*y-1) := by
  rw [east,smoothTransition.one_of_one_le (show 1 ≤ 128*y-1 by linarith)]
  ring

theorem east_bdd (u y : ℝ) : |east u y| ≤ 1 := by
  rcases le_total y (1/2) with h|h
  · exact (east_small u h).trans (by norm_num)
  rw [east_fixed u (by linarith : 1/64 ≤ y),abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

theorem east_cont (u : ℝ) (hy : 0 < y) : ContinuousAt (east u) y := by
  unfold east
  fun_prop (disch := positivity)


theorem extra_off (hy : y ≤ 0) : extra y = 0 := by
  rw [extra,smoothTransition.zero_of_nonpos hy,
    smoothTransition.zero_of_nonpos (by linarith : y/2 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : 4*y ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : y-1 ≤ 0)]
  ring

theorem ground_right (hy : 0 ≤ y) : foot y = 400-400*S (y/2) := by
  rw [foot,smoothTransition.zero_of_nonpos (by linarith : -y ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : -y-1 ≤ 0)]
  ring

theorem level_a (hy : y ∈ Icc (-2:ℝ) (-1)) : level y = 800-800*S (-y-1) := by
  rw [level,extra_off (by linarith [hy.2]),foot,
    smoothTransition.one_of_one_le (by linarith [hy.2] : 1 ≤ -y),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : y/2 ≤ 0)]
  ring

theorem level_b (hy : y ∈ Icc (-1:ℝ) 0) : level y = 400+400*S (-y) := by
  rw [level,extra_off hy.2,foot,
    smoothTransition.zero_of_nonpos (by linarith [hy.1] : -y-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : y/2 ≤ 0)]
  ring

theorem level_c (hy : y ∈ Icc (0:ℝ) 1) : level y = 400+300*S (4*y)+100*S y := by
  rw [level,ground_right hy.1,extra,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.2)]
  ring

theorem level_d (hy : y ∈ Icc (1:ℝ) 2) : level y = 800-800*S (y-1) := by
  rw [level,ground_right (by linarith [hy.1]),extra,smoothTransition.one_of_one_le hy.1,
    smoothTransition.one_of_one_le (by linarith [hy.1] : 1 ≤ 4*y)]
  ring


theorem up_a : StrictMonoOn level (Icc (-2) (-1)) := by
  intro s hs t ht he
  rw [level_a hs,level_a ht]
  have h (x : ℝ) (hx : x ∈ Icc (-2:ℝ) (-1)) : -x-1 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  linarith [step_strict (h t ht) (h s hs) (by linarith)]

theorem down_b : StrictAntiOn level (Icc (-1) 0) := by
  intro s hs t ht he
  rw [level_b hs,level_b ht]
  have h (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) : -x ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  linarith [step_strict (h t ht) (h s hs) (by linarith)]

theorem up_c : StrictMonoOn level (Icc 0 1) := by
  intro s hs t ht he
  rw [level_c hs,level_c ht]
  linarith [step_strict hs ht he,smoothTransition.monotone (by linarith : 4*s ≤ 4*t)]

theorem down_d : StrictAntiOn level (Icc 1 2) := by
  intro s hs t ht he
  rw [level_d hs,level_d ht]
  have h (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : x-1 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  linarith [step_strict (h s hs) (h t ht) (by linarith)]

theorem down_base : StrictAntiOn foot (Icc 0 2) := by
  intro s hs t ht he
  rw [ground_right hs.1,ground_right ht.1]
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 2) : x/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  linarith [step_strict (h s hs) (h t ht) (by linarith)]

@[simp] theorem pass_row : level 0 = 400 := by rw [level_b (by norm_num)];norm_num
@[simp] theorem left_row : level (-1) = 800 := by rw [level_b (by norm_num)];norm_num
@[simp] theorem right_row : level 1 = 800 := by rw [level_d (by norm_num)];norm_num
@[simp] theorem left_edge : level (-2) = 0 := by rw [level_a (by norm_num)];norm_num
@[simp] theorem right_edge : level 2 = 0 := by rw [level_d (by norm_num)];norm_num
@[simp] theorem base_mid : foot 0 = 400 := by rw [ground_right le_rfl];norm_num
@[simp] theorem base_end : foot 2 = 0 := by rw [ground_right (by norm_num)];norm_num


theorem extra_pos (hy : y ∈ Ioo (0:ℝ) 2) : 0 < extra y := by
  rcases le_total y 1 with h|h
  · have hr := up_c (by norm_num : (0:ℝ) ∈ _) ⟨hy.1.le,h⟩ hy.1
    have hb := down_base (by norm_num : (0:ℝ) ∈ _) (Ioo_subset_Icc_self hy) hy.1
    rw [pass_row,level] at hr
    rw [base_mid] at hb
    linarith
  have he := smoothTransition.monotone (by linarith [hy.2] : y-1 ≤ y/2)
  have hl := smoothTransition.lt_one_of_lt_one (by linarith [hy.2] : y-1 < 1)
  have hj := level_d (show y ∈ Icc (1:ℝ) 2 from ⟨h,hy.2.le⟩)
  rw [level,ground_right hy.1.le] at hj
  linarith

theorem extra_nonneg (hy : y ∈ strip) : 0 ≤ extra y := by
  rcases le_or_gt y 0 with h|h
  · rw [extra_off h]
  rcases hy.2.eq_or_lt with he|he
  · change y = 2 at he
    rw [he,show extra 2 = level 2-foot 2 by unfold level;ring,right_edge,base_end,sub_zero]
  exact (extra_pos ⟨h,he⟩).le

theorem foot_pos (hy : y ∈ Ioo (-2:ℝ) 2) : 0 < foot y := by
  rcases le_total 0 y with h|h
  · rw [← base_end]
    exact down_base ⟨h,hy.2.le⟩ (by norm_num) hy.2
  rw [show foot y = level y by rw [level,extra_off h,add_zero]]
  rcases le_total y (-1) with i|i
  · rw [← left_edge]
    exact up_a (by norm_num) ⟨hy.1.le,i⟩ hy.1
  have hj := down_b.antitoneOn ⟨i,h⟩ (by norm_num) h
  linarith [pass_row]

theorem foot_nonneg (hy : y ∈ strip) : 0 ≤ foot y := by
  rcases hy.1.eq_or_lt with h|h
  · change -2 = y at h
    rw [← h,show foot (-2) = level (-2) by rw [level,extra_off (by norm_num),add_zero],left_edge]
  rcases hy.2.eq_or_lt with i|i
  · change y = 2 at i
    rw [i,base_end]
  exact (foot_pos ⟨h,i⟩).le

theorem ceiling (hy : y ∈ strip) : level y ≤ 800 := by
  rcases le_total y (-1) with h|h
  · exact (up_a.monotoneOn ⟨hy.1,h⟩ (by norm_num) h).trans_eq left_row
  rcases le_total y 0 with i|i
  · exact (down_b.antitoneOn (by norm_num) ⟨h,i⟩ h).trans_eq left_row
  rcases le_total y 1 with j|j
  · exact (up_c.monotoneOn ⟨i,j⟩ (by norm_num) j).trans_eq right_row
  exact (down_d.antitoneOn (by norm_num) ⟨j,hy.2⟩ j).trans_eq right_row

theorem bridge (hy : y ∈ times) : 400 ≤ level y := by
  rw [← pass_row]
  rcases le_total y 0 with i|i
  · exact down_b.antitoneOn ⟨hy.1,i⟩ (by norm_num) i
  exact up_c.monotoneOn (by norm_num) ⟨i,hy.2⟩ i

end Water.Last
