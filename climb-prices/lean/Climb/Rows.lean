import Climb.Shape
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y r : ℝ}

theorem trench_L (i : Bool) (x : ℝ) (hr : r ≤ 0) : trench i x r = 799.95 := by
  rw [trench,pulse,before (by norm_num) hr,
    before (by norm_num) (show r ≤ 0.15 by linarith),
    before (by norm_num) (show r ≤ 0.14 by linarith),
    before (by norm_num) (show r ≤ 0.15 by linarith)]
  ring

theorem trench_R (i : Bool) (x : ℝ) (hr : 0.4 ≤ r) : trench i x r = bank x := by
  rw [trench,pulse,after (by norm_num) (show 0.15 ≤ r by linarith),
    after (by norm_num) hr,
    after (by norm_num) (show 0.15 ≤ r by linarith),
    after (by norm_num) (show 0.16 ≤ r by linarith)]
  ring

theorem trench_M (i : Bool) (x : ℝ) : trench i x 0.15 = bed x - cut i x := by
  rw [trench,pulse,after (by norm_num) (le_refl 0.15),
    before (by norm_num) (le_refl 0.15),
    after (by norm_num) (le_refl 0.15),
    before (by norm_num) (le_refl 0.15)]
  ring

theorem row0 (i : Bool) (x : ℝ) (hy : y ∈ Icc (-2:ℝ) (-1)) :
    raw i x y = Paired.segment (-2) (-1) (0) (top (-1) x) y := by
  rw [raw,
    before (a := -1) (b := -0.9) (y := y) (by norm_num) (by linarith [hy.2]),
    trench_L i x (r := y+0.9) (by linarith [hy.2]),
    before (a := -0.5) (b := 0) (y := y) (by norm_num) (by linarith [hy.2]),
    before (a := 0) (b := 1) (y := y) (by norm_num) (by linarith [hy.2]),
    before (a := 1) (b := 1.35) (y := y) (by norm_num) (by linarith [hy.2]),
    trench_L (!i) x (r := y-1.35) (by linarith [hy.2]),
    before (a := 1.75) (b := 2) (y := y) (by norm_num) (by linarith [hy.2])]
  unfold Paired.segment
  ring

theorem row1 (i : Bool) (x : ℝ) (hy : y ∈ Icc (-1:ℝ) (-0.9)) :
    raw i x y = Paired.segment (-1) (-0.9) (top (-1) x) (799.95) y := by
  rw [raw,
    after (a := -2) (b := -1) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_L i x (r := y+0.9) (by linarith [hy.2]),
    before (a := -0.5) (b := 0) (y := y) (by norm_num) (by linarith [hy.2]),
    before (a := 0) (b := 1) (y := y) (by norm_num) (by linarith [hy.2]),
    before (a := 1) (b := 1.35) (y := y) (by norm_num) (by linarith [hy.2]),
    trench_L (!i) x (r := y-1.35) (by linarith [hy.2]),
    before (a := 1.75) (b := 2) (y := y) (by norm_num) (by linarith [hy.2])]
  unfold Paired.segment
  ring

theorem row2 (i : Bool) (x : ℝ) (hy : y ∈ Icc (-0.9:ℝ) (-0.5)) :
    raw i x y = trench i x (y+0.9) := by
  rw [raw,
    after (a := -2) (b := -1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := -1) (b := -0.9) (y := y) (by norm_num) (by linarith [hy.1]),
    before (a := -0.5) (b := 0) (y := y) (by norm_num) (by linarith [hy.2]),
    before (a := 0) (b := 1) (y := y) (by norm_num) (by linarith [hy.2]),
    before (a := 1) (b := 1.35) (y := y) (by norm_num) (by linarith [hy.2]),
    trench_L (!i) x (r := y-1.35) (by linarith [hy.2]),
    before (a := 1.75) (b := 2) (y := y) (by norm_num) (by linarith [hy.2])]
  ring

theorem row3 (i : Bool) (x : ℝ) (hy : y ∈ Icc (-0.5:ℝ) 0) :
    raw i x y = Paired.segment (-0.5) 0 (bank x) (400) y := by
  rw [raw,
    after (a := -2) (b := -1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := -1) (b := -0.9) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_R i x (r := y+0.9) (by linarith [hy.1]),
    before (a := 0) (b := 1) (y := y) (by norm_num) (by linarith [hy.2]),
    before (a := 1) (b := 1.35) (y := y) (by norm_num) (by linarith [hy.2]),
    trench_L (!i) x (r := y-1.35) (by linarith [hy.2]),
    before (a := 1.75) (b := 2) (y := y) (by norm_num) (by linarith [hy.2])]
  unfold Paired.segment
  ring

theorem row4 (i : Bool) (x : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    raw i x y = Paired.segment 0 1 (400) (top 1 x) y := by
  rw [raw,
    after (a := -2) (b := -1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := -1) (b := -0.9) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_R i x (r := y+0.9) (by linarith [hy.1]),
    after (a := -0.5) (b := 0) (y := y) (by norm_num) (by linarith [hy.1]),
    before (a := 1) (b := 1.35) (y := y) (by norm_num) (by linarith [hy.2]),
    trench_L (!i) x (r := y-1.35) (by linarith [hy.2]),
    before (a := 1.75) (b := 2) (y := y) (by norm_num) (by linarith [hy.2])]
  unfold Paired.segment
  ring

theorem row5 (i : Bool) (x : ℝ) (hy : y ∈ Icc (1:ℝ) 1.35) :
    raw i x y = Paired.segment 1 1.35 (top 1 x) (799.95) y := by
  rw [raw,
    after (a := -2) (b := -1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := -1) (b := -0.9) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_R i x (r := y+0.9) (by linarith [hy.1]),
    after (a := -0.5) (b := 0) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := 0) (b := 1) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_L (!i) x (r := y-1.35) (by linarith [hy.2]),
    before (a := 1.75) (b := 2) (y := y) (by norm_num) (by linarith [hy.2])]
  unfold Paired.segment
  ring

theorem row6 (i : Bool) (x : ℝ) (hy : y ∈ Icc (1.35:ℝ) 1.75) :
    raw i x y = trench (!i) x (y-1.35) := by
  rw [raw,
    after (a := -2) (b := -1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := -1) (b := -0.9) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_R i x (r := y+0.9) (by linarith [hy.1]),
    after (a := -0.5) (b := 0) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := 0) (b := 1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := 1) (b := 1.35) (y := y) (by norm_num) (by linarith [hy.1]),
    before (a := 1.75) (b := 2) (y := y) (by norm_num) (by linarith [hy.2])]
  ring

theorem row7 (i : Bool) (x : ℝ) (hy : y ∈ Icc (1.75:ℝ) 2) :
    raw i x y = Paired.segment 1.75 2 (bank x) (0) y := by
  rw [raw,
    after (a := -2) (b := -1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := -1) (b := -0.9) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_R i x (r := y+0.9) (by linarith [hy.1]),
    after (a := -0.5) (b := 0) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := 0) (b := 1) (y := y) (by norm_num) (by linarith [hy.1]),
    after (a := 1) (b := 1.35) (y := y) (by norm_num) (by linarith [hy.1]),
    trench_R (!i) x (r := y-1.35) (by linarith [hy.1])]
  unfold Paired.segment
  ring

theorem at0L (i : Bool) (x : ℝ) : raw i x (-2) = 0 := by
  rw [row0 i x (by norm_num),Paired.segment,before (by norm_num) le_rfl]
  ring

theorem at0R (i : Bool) (x : ℝ) : raw i x (-1) = top (-1) x := by
  rw [row0 i x (by norm_num),Paired.segment,after (by norm_num) le_rfl]
  ring

theorem at1R (i : Bool) (x : ℝ) : raw i x (-0.9) = 799.95 := by
  rw [row1 i x (by norm_num),Paired.segment,after (by norm_num) le_rfl]
  ring

theorem at3L (i : Bool) (x : ℝ) : raw i x (-0.5) = bank x := by
  rw [row3 i x (by norm_num),Paired.segment,before (by norm_num) le_rfl]
  ring

theorem at3R (i : Bool) (x : ℝ) : raw i x 0 = 400 := by
  rw [row3 i x (by norm_num),Paired.segment,after (by norm_num) le_rfl]
  ring

theorem at4R (i : Bool) (x : ℝ) : raw i x 1 = top 1 x := by
  rw [row4 i x (by norm_num),Paired.segment,after (by norm_num) le_rfl]
  ring

theorem at5R (i : Bool) (x : ℝ) : raw i x 1.35 = 799.95 := by
  rw [row5 i x (by norm_num),Paired.segment,after (by norm_num) le_rfl]
  ring

theorem at7L (i : Bool) (x : ℝ) : raw i x 1.75 = bank x := by
  rw [row7 i x (by norm_num),Paired.segment,before (by norm_num) le_rfl]
  ring

theorem at7R (i : Bool) (x : ℝ) : raw i x 2 = 0 := by
  rw [row7 i x (by norm_num),Paired.segment,after (by norm_num) le_rfl]
  ring

theorem atFirst (i : Bool) (x : ℝ) : raw i x (-0.75) = bed x - cut i x := by
  rw [row2 i x (by norm_num),show (-0.75:ℝ) + 0.9 = 0.15 by norm_num,trench_M]

end Climb
