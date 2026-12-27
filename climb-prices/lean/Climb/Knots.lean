import Climb.Rings
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t a η p m : ℝ}

theorem l0 (h : t ≤ 0) : r0 t = 0 := before (by norm_num) h
theorem h0 (h : 0.1 ≤ t) : r0 t = 1 := after (by norm_num) h
theorem b0 (t : ℝ) : r0 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up0 : StrictMonoOn r0 (Icc 0 0.1) := ramp_strict (by norm_num)
theorem mo0 : Monotone r0 := ramp_mono (by norm_num)

theorem l1 (h : t ≤ 0.1) : r1 t = 0 := before (by norm_num) h
theorem h1 (h : 0.2 ≤ t) : r1 t = 1 := after (by norm_num) h
theorem b1 (t : ℝ) : r1 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up1 : StrictMonoOn r1 (Icc 0.1 0.2) := ramp_strict (by norm_num)
theorem mo1 : Monotone r1 := ramp_mono (by norm_num)

theorem l2 (h : t ≤ 0.2) : r2 t = 0 := before (by norm_num) h
theorem h2 (h : 0.25 ≤ t) : r2 t = 1 := after (by norm_num) h
theorem b2 (t : ℝ) : r2 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up2 : StrictMonoOn r2 (Icc 0.2 0.25) := ramp_strict (by norm_num)
theorem mo2 : Monotone r2 := ramp_mono (by norm_num)

theorem l3 (h : t ≤ 0.25) : r3 t = 0 := before (by norm_num) h
theorem h3 (h : 0.35 ≤ t) : r3 t = 1 := after (by norm_num) h
theorem b3 (t : ℝ) : r3 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up3 : StrictMonoOn r3 (Icc 0.25 0.35) := ramp_strict (by norm_num)
theorem mo3 : Monotone r3 := ramp_mono (by norm_num)

theorem l4 (h : t ≤ 0.35) : r4 t = 0 := before (by norm_num) h
theorem h4 (h : 0.4 ≤ t) : r4 t = 1 := after (by norm_num) h
theorem b4 (t : ℝ) : r4 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up4 : StrictMonoOn r4 (Icc 0.35 0.4) := ramp_strict (by norm_num)
theorem mo4 : Monotone r4 := ramp_mono (by norm_num)

theorem l5 (h : t ≤ 0.4) : r5 t = 0 := before (by norm_num) h
theorem h5 (h : 0.5 ≤ t) : r5 t = 1 := after (by norm_num) h
theorem b5 (t : ℝ) : r5 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up5 : StrictMonoOn r5 (Icc 0.4 0.5) := ramp_strict (by norm_num)
theorem mo5 : Monotone r5 := ramp_mono (by norm_num)

theorem l6 (h : t ≤ 0.5) : r6 t = 0 := before (by norm_num) h
theorem h6 (h : 0.75 ≤ t) : r6 t = 1 := after (by norm_num) h
theorem b6 (t : ℝ) : r6 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up6 : StrictMonoOn r6 (Icc 0.5 0.75) := ramp_strict (by norm_num)
theorem mo6 : Monotone r6 := ramp_mono (by norm_num)

theorem l7 (h : t ≤ 0.75) : r7 t = 0 := before (by norm_num) h
theorem h7 (h : 1 ≤ t) : r7 t = 1 := after (by norm_num) h
theorem b7 (t : ℝ) : r7 t ∈ Icc (0:ℝ) 1 := ⟨ramp_nn ..,ramp_le ..⟩
theorem up7 : StrictMonoOn r7 (Icc 0.75 1) := ramp_strict (by norm_num)
theorem mo7 : Monotone r7 := ramp_mono (by norm_num)

theorem mark_range (hu : |a| ≤ 1) (hx : x ∈ strip) :
    0 ≤ mark a x ∧ mark a x < 1 := by
  unfold mark
  rw [abs_le] at hu
  constructor
  · positivity
  nlinarith [show -3 ≤ x-a by linarith [hx.1,hu.2],show x-a ≤ 3 by linarith [hx.2,hu.1]]

theorem base_core (hp : p ∈ Ico (0:ℝ) 1) (t : ℝ) :
    0 ≤ p+(1-p)*r0 t ∧ p+(1-p)*r0 t ≤ 1 := by
  have hh := b0 t
  constructor <;> nlinarith [hp.1,hp.2,hh.1,hh.2]

theorem core_range (hp : p ∈ Ico (0:ℝ) 1) (t : ℝ) : core p t ∈ Icc (0:ℝ) 7 := by
  have ⟨ha,hb⟩ := base_core hp t
  unfold core
  constructor
  · linarith [(b1 t).1,(b2 t).1,(b3 t).1,(b4 t).1,(b5 t).1,(b6 t).1]
  linarith [(b1 t).2,(b2 t).2,(b3 t).2,(b4 t).2,(b5 t).2,(b6 t).2]

theorem high_range (he : Small η) (hp : p ∈ Ico (0:ℝ) 1) (t : ℝ) :
    high η p t ∈ Icc (400:ℝ) 800 := by
  unfold high
  obtain ⟨ha,hb⟩ := core_range hp t
  have hc : 0 < 400-7*η := by linarith [he.2]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb he.1.le,mul_le_mul_of_nonneg_left (b7 t).2 hc.le]
  linarith [mul_nonneg he.1.le ha,mul_nonneg hc.le (b7 t).1]

theorem near_top (he : Small η) (hp : p ∈ Ico (0:ℝ) 1) (ht : t ≤ 0.75) :
    800-7*η ≤ high η p t := by
  rw [high,l7 ht]
  linarith [mul_le_mul_of_nonneg_left (core_range hp t).2 he.1.le]

theorem high_same (η a p : ℝ) (ht : 0.1 ≤ t) : high η a t = high η p t := by
  rw [high,high,core,core,h0 ht]
  ring

theorem high_mono_mark (he : Small η) (ht : t = 0) {q : ℝ} (h : p < q) :
    high η q t < high η p t := by
  subst t
  unfold high core
  rw [l0 le_rfl]
  linarith [mul_lt_mul_of_pos_left h he.1]

theorem high_weak_mark (he : Small η) {q : ℝ} (h : p ≤ q) (t : ℝ) :
    high η q t ≤ high η p t := by
  have hq : p+(1-p)*r0 t ≤ q+(1-q)*r0 t := by nlinarith [(b0 t).2]
  unfold high core
  linarith [mul_le_mul_of_nonneg_left hq he.1.le]

theorem high_top (η p : ℝ) : high η p 0 = 800 - η*p := by
  rw [high,core,l0 (by norm_num),l1 (by norm_num),l2 (by norm_num),l3 (by norm_num),l4 (by norm_num),l5 (by norm_num),l6 (by norm_num),l7 (by norm_num)]
  ring
theorem high_valley (η p : ℝ) : high η p 1 = 400 := by
  rw [high,core,h0 (by norm_num),h1 (by norm_num),h2 (by norm_num),h3 (by norm_num),h4 (by norm_num),h5 (by norm_num),h6 (by norm_num),h7 (by norm_num)]
  ring
theorem high_screen (η p : ℝ) : high η p 0.5 = 800-6*η := by
  rw [high,core,h0 (by norm_num),h1 (by norm_num),h2 (by norm_num),h3 (by norm_num),h4 (by norm_num),h5 (by norm_num),l6 (by norm_num),l7 (by norm_num)]
  ring

theorem depth_left (η m : ℝ) (h : t ≤ 0.1) : depth η m t = 0 := by
  rw [depth,l1 h,l2 (by linarith),l4 (by linarith),l5 (by linarith)]
  ring
theorem depth_right (η m : ℝ) (h : 0.5 ≤ t) : depth η m t = 0 := by
  rw [depth,h1 (by linarith),h2 (by linarith),h4 (by linarith),h5 h]
  ring
theorem depth_core (η m : ℝ) (h : t ∈ Icc (0.25:ℝ) 0.35) :
    depth η m t = 12+(50-100*m)*η := by
  rw [depth,h1 (by linarith [h.1]),h2 h.1,l4 h.2,l5 (by linarith [h.2])]
  ring
theorem depth_shift (η m : ℝ) (h : t ∈ Icc (0.2:ℝ) 0.4) :
    depth η m t = 12-100*η + η*(150-100*m)*(r2 t-r4 t) := by
  rw [depth,h1 h.1,l5 h.2]
  ring
theorem depth_finish (η m : ℝ) (h : 0.4 ≤ t) :
    depth η m t = (12-100*η)*(1-r5 t)^2 := by
  rw [depth,h1 (by linarith),h2 (by linarith),h4 h]
  ring

end Climb.Ring
