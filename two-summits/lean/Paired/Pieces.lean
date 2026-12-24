import Paired.Basic

/-! Checking the table of knots. Each time span reduces to a single segment.
A and B denote the shallow and deep examples respectively. -/
noncomputable section
open Set Real TwoSummits
namespace Paired

variable {x y : ℝ} {deep : Bool}

local macro "flattenSteps" : tactic => `(tactic|
  (simp (disch := grind) only [before,after] <;> ring))

theorem mid_off (deep : Bool) (hy : y ≤ -1/4 ∨ 1/4 ≤ y) : middleLoss deep y = 0 := by
  rcases hy with hy|hy <;> cases deep <;> simp [middleLoss] <;> flattenSteps

theorem rear_off (deep : Bool) (hy : y ≤ 5/4) : rearLoss deep y = 0 := by
  cases deep <;> simp [rearLoss] <;> flattenSteps

theorem rear_full (deep : Bool) (hy : 15/8 ≤ y) : rearLoss deep y = 360 := by
  cases deep <;> simp [rearLoss] <;> flattenSteps

theorem outside_eq (deep other : Bool)
    (h₁ : y ≤ -1/4 ∨ 1/4 ≤ y) (h₂ : y ≤ 5/4 ∨ 15/8 ≤ y) :
    row deep y = row other y := by
  unfold row
  rw [mid_off deep h₁,mid_off other h₁]
  rcases h₂ with h|h
  · rw [rear_off deep h,rear_off other h]
  · rw [rear_full deep h,rear_full other h]

theorem mid_formula (deep : Bool) (hy : y ∈ Icc (-1/4:ℝ) (1/4)) :
    row deep y = 720 - middleLoss deep y := by
  obtain ⟨ha,hb⟩ := hy
  rw [row,rear_off deep (by linarith)]
  flattenSteps

theorem rear_formula (deep : Bool) (hy : y ∈ Icc (5/4:ℝ) (15/8)) :
    row deep y = 720 - rearLoss deep y := by
  obtain ⟨ha,hb⟩ := hy
  rw [row,mid_off deep (Or.inr (by linarith))]
  flattenSteps

theorem spine_mid (hy : y ∈ Icc (-1/4:ℝ) (1/4)) : spine y = 0 := by
  obtain ⟨ha,hb⟩ := hy
  unfold spine
  flattenSteps

theorem spine_rear (hy : 5/4 ≤ y) : spine y = 0 := by
  unfold spine
  flattenSteps

theorem part_near (deep : Bool) :
    EqOn (segment (-2) (-1) 0 800) (row deep) (Icc (-2) (-1)) := by
  rintro y ⟨ha,hb⟩
  rw [row,mid_off deep (Or.inl (by linarith)),rear_off deep (by linarith)]
  unfold segment
  flattenSteps

theorem line_near : EqOn (segment (-2) (-1) 0 (-1)) spine (Icc (-2) (-1)) := by
  rintro y ⟨ha,hb⟩
  unfold segment spine
  flattenSteps

theorem part_down (deep : Bool) :
    EqOn (segment (-1) (-1/4) 800 720) (row deep) (Icc (-1) (-1/4)) := by
  rintro y ⟨ha,hb⟩
  rw [row,mid_off deep (Or.inl (by linarith)),rear_off deep (by linarith)]
  unfold segment
  flattenSteps

theorem line_down : EqOn (segment (-1) (-1/4) (-1) 0) spine (Icc (-1) (-1/4)) := by
  rintro y ⟨ha,hb⟩
  unfold segment spine
  flattenSteps

theorem part_up (deep : Bool) :
    EqOn (segment (1/4) 1 720 800) (row deep) (Icc (1/4) 1) := by
  rintro y ⟨ha,hb⟩
  rw [row,mid_off deep (Or.inr (by linarith)),rear_off deep (by linarith)]
  unfold segment
  flattenSteps

theorem line_up : EqOn (segment (1/4) 1 0 1) spine (Icc (1/4) 1) := by
  rintro y ⟨ha,hb⟩
  unfold segment spine
  flattenSteps

theorem part_back (deep : Bool) :
    EqOn (segment 1 (5/4) 800 720) (row deep) (Icc 1 (5/4)) := by
  rintro y ⟨ha,hb⟩
  rw [row,mid_off deep (Or.inr (by linarith)),rear_off deep (by linarith)]
  unfold segment
  flattenSteps

theorem line_back : EqOn (segment 1 (5/4) 1 0) spine (Icc 1 (5/4)) := by
  rintro y ⟨ha,hb⟩
  unfold segment spine
  flattenSteps

theorem part_tail (deep : Bool) :
    EqOn (segment (15/8) 2 360 0) (row deep) (Icc (15/8) 2) := by
  rintro y ⟨ha,hb⟩
  rw [row,mid_off deep (Or.inr (by linarith)),rear_full deep (by linarith)]
  unfold segment
  flattenSteps

theorem part_A₁ :
    EqOn (segment (-1/4) 0 720 710) (row false) (Icc (-1/4) 0) := by
  rintro y ⟨ha,hb⟩
  rw [mid_formula false ⟨by linarith,by linarith⟩]
  simp [middleLoss,segment]
  flattenSteps

theorem part_A₂ :
    EqOn (segment 0 (1/4) 710 720) (row false) (Icc 0 (1/4)) := by
  rintro y ⟨ha,hb⟩
  rw [mid_formula false ⟨by linarith,by linarith⟩]
  simp [middleLoss,segment]
  flattenSteps

theorem part_A₃ :
    EqOn (segment (5/4) (11/8) 720 710) (row false) (Icc (5/4) (11/8)) := by
  rintro y ⟨ha,hb⟩
  rw [rear_formula false ⟨by linarith,by linarith⟩]
  simp [rearLoss,segment]
  flattenSteps

theorem part_A₄ :
    EqOn (segment (11/8) (15/8) 710 360) (row false) (Icc (11/8) (15/8)) := by
  rintro y ⟨ha,hb⟩
  rw [rear_formula false ⟨by linarith,by linarith⟩]
  simp [rearLoss,segment]
  flattenSteps

theorem part_B₁ :
    EqOn (segment (-1/4) (-1/8) 720 710) (row true) (Icc (-1/4) (-1/8)) := by
  rintro y ⟨ha,hb⟩
  rw [mid_formula true ⟨by linarith,by linarith⟩]
  simp [middleLoss,segment]
  flattenSteps

theorem part_B₂ :
    EqOn (segment (-1/8) 0 710 360) (row true) (Icc (-1/8) 0) := by
  rintro y ⟨ha,hb⟩
  rw [mid_formula true ⟨by linarith,by linarith⟩]
  simp [middleLoss,segment]
  flattenSteps

theorem part_B₃ :
    EqOn (segment 0 (1/8) 360 710) (row true) (Icc 0 (1/8)) := by
  rintro y ⟨ha,hb⟩
  rw [mid_formula true ⟨by linarith,by linarith⟩]
  simp [middleLoss,segment]
  flattenSteps

theorem part_B₄ :
    EqOn (segment (1/8) (1/4) 710 720) (row true) (Icc (1/8) (1/4)) := by
  rintro y ⟨ha,hb⟩
  rw [mid_formula true ⟨by linarith,by linarith⟩]
  simp [middleLoss,segment]
  flattenSteps

theorem part_B₅ :
    EqOn (segment (5/4) (13/8) 720 710) (row true) (Icc (5/4) (13/8)) := by
  rintro y ⟨ha,hb⟩
  rw [rear_formula true ⟨by linarith,by linarith⟩]
  simp [rearLoss,segment]
  flattenSteps

theorem part_B₆ :
    EqOn (segment (13/8) (15/8) 710 360) (row true) (Icc (13/8) (15/8)) := by
  rintro y ⟨ha,hb⟩
  rw [rear_formula true ⟨by linarith,by linarith⟩]
  simp [rearLoss,segment]
  flattenSteps

end Paired
