import Climb.Knots
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y z t X Y : ℝ}

theorem halfStep : smoothTransition (1/2) = 1/2 := by
  have h := step_flip (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  linarith

theorem side_half : side 1.6 = 0.5 := by
  rw [side_abs,ramp]
  norm_num
  exact halfStep

theorem long_half : long 0.5 = 0.5 := by
  rw [long_abs]
  norm_num
  exact halfStep

theorem side_shift (h : |x| ≤ |X|) : side x ≤ side X := by
  rw [side_abs,side_abs]
  exact ramp_mono (by norm_num) h
theorem long_shift (h : |y| ≤ |Y|) : long y ≤ long Y := by
  rw [long_abs,long_abs]
  exact smoothTransition.monotone h
theorem side_step (hl : 1.2 ≤ |x|) (hu : |X| ≤ 2) (h : |x| < |X|) : side x < side X := by
  rw [side_abs,side_abs]
  exact ramp_strict (by norm_num) ⟨hl,h.le.trans hu⟩ ⟨hl.trans h.le,hu⟩ h
theorem long_step (hu : |Y| ≤ 1) (h : |y| < |Y|) : long y < long Y := by
  rw [long_abs,long_abs]
  exact step_strict ⟨abs_nonneg _,h.le.trans hu⟩ ⟨abs_nonneg _,hu⟩ h

theorem long_lt (hy : |y| < 1) : long y < 1 := by
  rw [long_abs]
  exact smoothTransition.lt_one_of_lt_one hy
theorem side_lt (hx : |x| < 2) : side x < 1 := by
  rw [side_abs,ramp]
  exact smoothTransition.lt_one_of_lt_one ((div_lt_iff₀ (by norm_num : 0 < (2:ℝ)-1.2)).mpr
    (by linarith))

theorem layer_step_x (hy : |y| < 1) (hx : 1.2 ≤ |x|) (hu : |X| ≤ 2) (h : |x| < |X|) :
    layer x y < layer X y := by
  unfold layer
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right (sub_lt_sub_left (side_step hx hu h) _)
    (sub_pos.mpr (long_lt hy))) _

theorem layer_step_y (hx : |x| < 2) (hu : |Y| ≤ 1) (h : |y| < |Y|) :
    layer x y < layer x Y := by
  unfold layer
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left (long_step hu h) _)
    (sub_pos.mpr (side_lt hx))) _

theorem layer_le_x (y : ℝ) (h : |x| ≤ |X|) : layer x y ≤ layer X y := by
  unfold layer
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left (side_shift h) _)
    (sub_nonneg.mpr (long_range y).2)) _
theorem layer_le_y (x : ℝ) (h : |y| ≤ |Y|) : layer x y ≤ layer x Y := by
  unfold layer
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left (long_shift h) _)
    (sub_nonneg.mpr (side_range x).2)) _

theorem box_in (h : layer x y ≤ 0.5) : |x| ≤ 1.6 ∧ |y| ≤ 0.5 := by
  constructor
  · by_contra! hx
    have hl := (side_le x y).trans h
    by_cases hu : 2 ≤ |x|
    · rw [side_one hu] at hl
      norm_num at hl
    have hh := side_step (x := 1.6) (by norm_num) (not_le.mp hu).le (by rw [abs_of_pos (by norm_num)]; exact hx)
    linarith [side_half]
  by_contra! hy
  have hl := (long_le x y).trans h
  by_cases hu : 1 ≤ |y|
  · rw [long_one hu] at hl
    norm_num at hl
  have hh := long_step (y := 0.5) (not_le.mp hu).le (by rw [abs_of_pos (by norm_num)]; exact hy)
  linarith [long_half]

theorem box_le (hx : |x| ≤ 1.6) (hy : |y| ≤ 0.5) : layer x y ≤ 0.75 := by
  have hs : side x ≤ 0.5 := (side_shift (X := 1.6) (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1.6)]; exact hx)).trans_eq side_half
  have hl : long y ≤ 0.5 := (long_shift (Y := 0.5) (by rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5)]; exact hy)).trans_eq long_half
  unfold layer
  nlinarith

theorem box_border (h : |x| = 1.6 ∨ |y| = 0.5) : 0.5 ≤ layer x y := by
  rcases h with h|h
  · exact side_half.ge.trans ((side_shift (X := x) (by rw [abs_of_pos (by norm_num)]; exact h.ge)).trans (side_le x y))
  exact long_half.ge.trans ((long_shift (Y := y) (by rw [abs_of_pos (by norm_num)]; exact h.ge)).trans (long_le x y))

theorem layer_start (hx : |x| ≤ 1.2) (h : 0.1 ≤ layer x y) : 1/15 < |y| := by
  rw [layer_mid hx,long_abs] at h
  by_contra! hy
  linarith [smoothTransition.monotone hy,small_step]

theorem edge_even (x : ℝ) : edge (-x) = edge x := by rw [edge_eq,edge_eq,abs_neg]

theorem edge_nn (x : ℝ) : 0 ≤ edge x := mul_nonneg (ramp_nn ..) (ramp_nn ..)

theorem edge_anti (h : |x| ≤ |X|) : edge X ≤ edge x := by
  rw [edge_eq,edge_eq]
  exact smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))

theorem clear_edges (h : layer x y ≤ 0.5) : edge x * edge (y-1) = 1 := by
  have ⟨hx,hy⟩ := box_in h
  rw [edge_one hx,edge_one (abs_le.mpr ⟨by linarith [(abs_le.mp hy).1],
    by linarith [(abs_le.mp hy).2]⟩),one_mul]

end Climb.Ring
