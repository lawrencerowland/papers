import Paired.Pieces

/-! Four strict arms meet at the two peaks and the pass. -/
noncomputable section
open Set Real TwoSummits
namespace Paired

variable {a b l h x y : ℝ} {f : ℝ → ℝ}

theorem up_on (he : EqOn (segment a b l h) f (Icc a b)) (hab : a < b) (hup : l < h) :
    StrictMonoOn f (Icc a b) :=
  (segment_up hab hup).congr he

theorem down_on (he : EqOn (segment a b l h) f (Icc a b)) (hab : a < b) (hdn : h < l) :
    StrictAntiOn f (Icc a b) :=
  (segment_down hab hdn).congr he

theorem start_at (he : EqOn (segment a b l h) f (Icc a b)) (hab : a < b) :
    f a = l := by
  rw [← he (left_mem_Icc.mpr hab.le),segment,before hab le_rfl]
  ring

theorem end_at (he : EqOn (segment a b l h) f (Icc a b)) (hab : a < b) :
    f b = h := by
  rw [← he (right_mem_Icc.mpr hab.le),segment,after hab le_rfl]
  ring

theorem first_ascent (deep : Bool) : StrictMonoOn (row deep) (Icc (-2) (-1)) :=
  up_on (part_near deep) (by norm_num) (by norm_num)

theorem descent (deep : Bool) : StrictAntiOn (row deep) (Icc (-1) 0) := by
  refine anti_join (v := -1/4) (by norm_num) (by norm_num)
    (down_on (part_down deep) (by norm_num) (by norm_num)) ?_
  cases deep
  · exact down_on part_A₁ (by norm_num) (by norm_num)
  · exact anti_join (v := -1/8) (by norm_num) (by norm_num)
      (down_on part_B₁ (by norm_num) (by norm_num))
      (down_on part_B₂ (by norm_num) (by norm_num))

theorem ascent (deep : Bool) : StrictMonoOn (row deep) (Icc 0 1) := by
  refine mono_join (v := 1/4) (by norm_num) (by norm_num) ?_
    (up_on (part_up deep) (by norm_num) (by norm_num))
  cases deep
  · exact up_on part_A₂ (by norm_num) (by norm_num)
  · exact mono_join (v := 1/8) (by norm_num) (by norm_num)
      (up_on part_B₃ (by norm_num) (by norm_num))
      (up_on part_B₄ (by norm_num) (by norm_num))

theorem last_descent (deep : Bool) : StrictAntiOn (row deep) (Icc 1 2) := by
  refine anti_join (v := 5/4) (by norm_num) (by norm_num)
    (down_on (part_back deep) (by norm_num) (by norm_num)) ?_
  refine anti_join (v := 15/8) (by norm_num) (by norm_num) ?_
    (down_on (part_tail deep) (by norm_num) (by norm_num))
  cases deep
  · exact anti_join (v := 11/8) (by norm_num) (by norm_num)
      (down_on part_A₃ (by norm_num) (by norm_num))
      (down_on part_A₄ (by norm_num) (by norm_num))
  · exact anti_join (v := 13/8) (by norm_num) (by norm_num)
      (down_on part_B₅ (by norm_num) (by norm_num))
      (down_on part_B₆ (by norm_num) (by norm_num))

@[simp] theorem start_zero (deep : Bool) : row deep (-2) = 0 :=
  start_at (part_near deep) (by norm_num)

@[simp] theorem first_top (deep : Bool) : row deep (-1) = 800 :=
  end_at (part_near deep) (by norm_num)

@[simp] theorem second_top (deep : Bool) : row deep 1 = 800 :=
  end_at (part_up deep) (by norm_num)

@[simp] theorem finish_zero (deep : Bool) : row deep 2 = 0 :=
  end_at (part_tail deep) (by norm_num)

@[simp] theorem pass_level (deep : Bool) : row deep 0 = saddle deep := by
  cases deep
  · exact end_at part_A₁ (by norm_num)
  · exact end_at part_B₂ (by norm_num)

@[simp] theorem left_spine : spine (-1) = -1 := end_at line_near (by norm_num)
@[simp] theorem right_spine : spine 1 = 1 := end_at line_up (by norm_num)
@[simp] theorem centre_spine : spine 0 = 0 := spine_mid (by norm_num)

theorem pass_pos (deep : Bool) : 0 < saddle deep := by cases deep <;> norm_num [saddle]

theorem pass_low (deep : Bool) : saddle deep < 800 := by cases deep <;> norm_num [saddle]

theorem ramp_range (a b y : ℝ) : 0 ≤ ramp a b y ∧ ramp a b y ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem spine_range (hy : y ∈ strip) : |spine y| ≤ 1 := by
  rw [abs_le]
  obtain ⟨ha,hb⟩ := hy
  rcases le_total y (-1) with h|h
  · rw [← line_near (show y ∈ Icc (-2:ℝ) (-1) from ⟨ha,h⟩),segment]
    constructor <;> linarith [ramp_range (-2) (-1) y]
  rcases le_total y (-1/4) with h'|h'
  · rw [← line_down (show y ∈ Icc (-1:ℝ) (-1/4) from ⟨h,h'⟩),segment]
    constructor <;> linarith [ramp_range (-1) (-1/4) y]
  rcases le_total y (1/4) with h|h
  · rw [spine_mid ⟨h',h⟩]; norm_num
  rcases le_total y 1 with h'|h'
  · rw [← line_up (show y ∈ Icc (1/4:ℝ) 1 from ⟨h,h'⟩),segment]
    constructor <;> linarith [ramp_range (1/4) 1 y]
  rcases le_total y (5/4) with h|h
  · rw [← line_back (show y ∈ Icc (1:ℝ) (5/4) from ⟨h',h⟩),segment]
    constructor <;> linarith [ramp_range 1 (5/4) y]
  rw [spine_rear h]; norm_num

theorem spine_mem (hy : y ∈ strip) : spine y ∈ strip := by
  have h := abs_le.mp (spine_range hy)
  constructor <;> linarith

theorem mid_bound (deep : Bool) (hy : y ∈ Icc (-1/4:ℝ) (1/4)) :
    row deep y ≤ 720 := by
  obtain ⟨ha,hb⟩ := hy
  rcases le_total y 0 with h|h
  · rw [← end_at (part_down deep) (by norm_num)]
    exact (descent deep).antitoneOn (by norm_num) ⟨by linarith,h⟩ ha
  rw [← start_at (part_up deep) (by norm_num)]
  exact (ascent deep).monotoneOn ⟨h,by linarith⟩ (by norm_num) hb

theorem rear_bound (deep : Bool) (ha : 5/4 ≤ y) (hb : y ≤ 2) :
    row deep y ≤ 720 := by
  rw [← end_at (part_back deep) (by norm_num)]
  exact (last_descent deep).antitoneOn (by norm_num) ⟨by linarith,hb⟩ ha

theorem coupled (deep : Bool) (hy : y ∈ strip) :
    row deep y ≤ 720 + 80*|spine y| := by
  obtain ⟨ha,hb⟩ := hy
  rcases le_total y (-1) with h|h
  · have hm : y ∈ Icc (-2:ℝ) (-1) := ⟨ha,h⟩
    rw [← part_near deep hm,← line_near hm,segment,segment]
    have hne := neg_le_abs ((0:ℝ) + (-1-0)*ramp (-2) (-1) y)
    linarith [ramp_range (-2) (-1) y]
  rcases le_total y (-1/4) with h'|h'
  · have hm : y ∈ Icc (-1:ℝ) (-1/4) := ⟨h,h'⟩
    have he : row deep y = 720 - 80*spine y := by
      rw [← part_down deep hm,← line_down hm,segment,segment]; ring
    linarith [neg_le_abs (spine y)]
  rcases le_total y (1/4) with h|h
  · linarith [mid_bound deep ⟨h',h⟩,abs_nonneg (spine y)]
  rcases le_total y 1 with h'|h'
  · have hm : y ∈ Icc (1/4:ℝ) 1 := ⟨h,h'⟩
    have he : row deep y = 720 + 80*spine y := by
      rw [← part_up deep hm,← line_up hm,segment,segment]; ring
    linarith [le_abs_self (spine y)]
  rcases le_total y (5/4) with h|h
  · have hm : y ∈ Icc (1:ℝ) (5/4) := ⟨h',h⟩
    have he : row deep y = 720 + 80*spine y := by
      rw [← part_back deep hm,← line_back hm,segment,segment]; ring
    linarith [le_abs_self (spine y)]
  linarith [rear_bound deep h hb,abs_nonneg (spine y)]

end Paired
