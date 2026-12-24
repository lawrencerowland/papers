import Paired.Original
/-! The third table of §9 before relocating the rear summit. -/
noncomputable section
open Set Real TwoSummits
open scoped ContDiff
namespace Paired.Third
open Sard

def R (y : ℝ) :=
  800*ramp (-2) (-1) y - 80*ramp (-1) (-1/4) y +
  80*ramp (-1/4) (1/2) y - 80*ramp (1/2) (3/4) y -
  10*ramp (3/4) (11/8) y - 350*ramp (11/8) (15/8) y -
  360*ramp (15/8) 2 y

def p (y : ℝ) :=
  -ramp (-2) (-1) y + ramp (-1) (-1/4) y +
   ramp (-1/4) (1/2) y - ramp (1/2) (3/4) y

theorem R_smooth : ContDiff ℝ ∞ R := by unfold R;fun_prop
theorem p_smooth : ContDiff ℝ ∞ p := by unfold p;fun_prop

local macro "reduceRamps" : tactic => `(tactic|
  (simp (disch := grind) only [before,after] <;> ring))

theorem near_R : EqOn (segment (-2) (-1) 0 800) R (Icc (-2) (-1)) := by
  rintro y ⟨ha,hb⟩
  unfold R segment
  reduceRamps

theorem near_p : EqOn (segment (-2) (-1) 0 (-1)) p (Icc (-2) (-1)) := by
  rintro y ⟨ha,hb⟩
  unfold p segment
  reduceRamps

theorem slope_R : EqOn (segment (-1) (-1/4) 800 720) R (Icc (-1) (-1/4)) := by
  rintro y ⟨ha,hb⟩
  unfold R segment
  reduceRamps

theorem slope_p : EqOn (segment (-1) (-1/4) (-1) 0) p (Icc (-1) (-1/4)) := by
  rintro y ⟨ha,hb⟩
  unfold p segment
  reduceRamps

theorem rise_R : EqOn (segment (-1/4) (1/2) 720 800) R (Icc (-1/4) (1/2)) := by
  rintro y ⟨ha,hb⟩
  unfold R segment
  reduceRamps

theorem rise_p : EqOn (segment (-1/4) (1/2) 0 1) p (Icc (-1/4) (1/2)) := by
  rintro y ⟨ha,hb⟩
  unfold p segment
  reduceRamps

theorem fall_R : EqOn (segment (1/2) (3/4) 800 720) R (Icc (1/2) (3/4)) := by
  rintro y ⟨ha,hb⟩
  unfold R segment
  reduceRamps

theorem fall_p : EqOn (segment (1/2) (3/4) 1 0) p (Icc (1/2) (3/4)) := by
  rintro y ⟨ha,hb⟩
  unfold p segment
  reduceRamps

theorem upper_R : EqOn (segment (3/4) (11/8) 720 710) R (Icc (3/4) (11/8)) := by
  rintro y ⟨ha,hb⟩
  unfold R segment
  reduceRamps

theorem lower_R : EqOn (segment (11/8) (15/8) 710 360) R (Icc (11/8) (15/8)) := by
  rintro y ⟨ha,hb⟩
  unfold R segment
  reduceRamps

theorem tail_R : EqOn (segment (15/8) 2 360 0) R (Icc (15/8) 2) := by
  rintro y ⟨ha,hb⟩
  unfold R segment
  reduceRamps

theorem last_p {y : ℝ} (hy : 3/4 ≤ y) : p y = 0 := by
  unfold p
  reduceRamps

theorem zero_R {y : ℝ} (hy : y ≤ -2 ∨ 2 ≤ y) : R y = 0 := by
  rcases hy with hy|hy <;> unfold R <;> reduceRamps

theorem p_range (y : ℝ) (hy : y ∈ strip) : |p y| ≤ 1 := by
  rw [abs_le]
  rcases le_total y (-1) with h|h0
  · rw [← near_p ⟨hy.1,h⟩,segment]
    have ⟨hu,hv⟩ := ramp_range (-2) (-1) y
    constructor <;> linarith
  rcases le_total y (-1/4) with h|h1
  · rw [← slope_p ⟨h0,h⟩,segment]
    have ⟨hu,hv⟩ := ramp_range (-1) (-1/4) y
    constructor <;> linarith
  rcases le_total y (1/2) with h|h2
  · rw [← rise_p ⟨h1,h⟩,segment]
    have ⟨hu,hv⟩ := ramp_range (-1/4) (1/2) y
    constructor <;> linarith
  rcases le_total y (3/4) with h|h3
  · rw [← fall_p ⟨h2,h⟩,segment]
    have ⟨hu,hv⟩ := ramp_range (1/2) (3/4) y
    constructor <;> linarith
  rw [last_p h3]
  norm_num

theorem falls : StrictAntiOn R (Icc (1/2) 2) := by
  refine anti_join (v := 3/4) (by norm_num) (by norm_num)
    (down_on fall_R (by norm_num) (by norm_num)) ?_
  refine anti_join (v := 11/8) (by norm_num) (by norm_num)
    (down_on upper_R (by norm_num) (by norm_num)) ?_
  exact anti_join (v := 15/8) (by norm_num) (by norm_num)
    (down_on lower_R (by norm_num) (by norm_num))
    (down_on tail_R (by norm_num) (by norm_num))

def raw : Crest where
  R := R
  p := p
  k := 1/80
  b := -1/4
  q := 1/2
  smoothR := R_smooth
  smoothP := p_smooth
  curvature := by norm_num
  centre := by norm_num
  rear := by norm_num
  near0 := start_at near_R (by norm_num)
  far0 := end_at tail_R (by norm_num)
  near800 := end_at near_R (by norm_num)
  far800 := end_at rise_R (by norm_num)
  p0 := end_at near_p (by norm_num)
  p1 := end_at rise_p (by norm_num)
  rangeP := p_range
  base := by rw [end_at slope_R (by norm_num)]; norm_num
  rise₁ := up_on near_R (by norm_num) (by norm_num)
  fall₁ := down_on slope_R (by norm_num) (by norm_num)
  rise₂ := up_on rise_R (by norm_num) (by norm_num)
  fall₂ := falls

theorem raw_height (x y : ℝ) : raw.hill (x,y) = colHeight x (p y) (R y) :=
  filled_eq x (p y) (R y)
theorem raw_zero (x : ℝ) {y : ℝ} (hy : y ≤ -2 ∨ 2 ≤ y) : raw.hill (x,y) = 0 := by
  simp [raw_height,zero_R hy,colHeight]
theorem raw_pass : raw.R raw.b = 720 := end_at slope_R (by norm_num [raw])
end Paired.Third
