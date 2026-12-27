import Climb.Rows
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y r : ℝ}

theorem base_bounds (hx : x ∈ strip) :
    799.78 ≤ bank x ∧ bank x ≤ 799.82 ∧ 784 ≤ bed x ∧ bed x ≤ 799.9 := by
  unfold bed bank
  have h := loss_range x
  constructor
  · linarith [hx.1]
  refine ⟨by linarith [hx.2],by linarith [hx.1,h.2],by linarith [hx.2,h.1]⟩

theorem high (hx : x ∈ strip) {u : ℝ} (hu : |u| ≤ 1) :
    799.95 < top u x ∧ top u x ≤ 800 := by
  rw [abs_le] at hu
  unfold top
  constructor
  · nlinarith [show -3 ≤ x-u by linarith [hx.1,hu.2],
      show x-u ≤ 3 by linarith [hx.2,hu.1]]
  nlinarith [sq_nonneg (x-u)]

theorem trench_before (i : Bool) (x : ℝ) (hr : r ≤ 0.15) :
    trench i x r = Paired.segment 0 0.15 799.95 (bed x) r - cut i x * ramp 0.14 0.15 r := by
  rw [trench, pulse, Paired.segment, before (by norm_num) hr, before (by norm_num) hr]
  ring

theorem trench_after (i : Bool) (x : ℝ) (hr : 0.15 ≤ r) :
    trench i x r = Paired.segment 0.15 0.4 (bed x) (bank x) r -
    cut i x * (1 - ramp 0.15 0.16 r) := by
  rw [trench, pulse, Paired.segment, after (by norm_num) hr, after (by norm_num) hr]
  ring

theorem trench_sub {a b c d : ℝ} (h : a < b) (k : d ≤ c) : a-c < b-d := by linarith

theorem trench_drop (i : Bool) (hx : x ∈ strip) :
    StrictAntiOn (trench i x) (Icc 0 0.15) := by
  intro r hr t ht hrt
  rw [trench_before i x hr.2,trench_before i x ht.2]
  exact trench_sub (segment_down (by norm_num)
    (by linarith [(base_bounds hx).2.2.2]) hr ht hrt)
    (mul_le_mul_of_nonneg_left (ramp_mono (by norm_num) hrt.le) (cut_range i x).1)

theorem trench_rise (i : Bool) (h : 0 < loss x) :
    StrictMonoOn (trench i x) (Icc 0.15 0.4) := by
  intro r hr t ht hrt
  rw [trench_after i x hr.1,trench_after i x ht.1]
  exact trench_sub (segment_up (by norm_num) (sub_lt_self _ h) hr ht hrt)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (ramp_mono (by norm_num) hrt.le) _) (cut_range i x).1)

theorem trench_fall (i : Bool) (h : loss x < 0) :
    StrictAntiOn (trench i x) (Icc 0.15 0.4) := by
  intro r hr t ht hrt
  rw [trench_after i x hr.1,trench_after i x ht.1,off_of_le i h.le,zero_mul,zero_mul,
    sub_zero,sub_zero]
  exact segment_down (by norm_num) (by unfold bed; linarith) hr ht hrt

theorem trench_flat (i : Bool) (h : loss x = 0) (hr : 0.15 ≤ r) :
    trench i x r = bank x := by
  rw [trench_after i x hr,off_of_le i h.le,Paired.segment,bed,h]
  ring

theorem trench_bounds (i : Bool) (hx : x ∈ strip) (hr : r ∈ Icc (0:ℝ) 0.4) :
    780 ≤ trench i x r ∧ trench i x r ≤ 799.95 := by
  have ⟨ha,hb,hc,hd⟩ := base_bounds hx
  have hm := cut_range i x
  have hl := trench_L i x (show (0:ℝ) ≤ 0 by norm_num)
  have he := trench_R i x (show (0.4:ℝ) ≤ 0.4 by norm_num)
  rcases le_total r 0.15 with ht|ht
  · have hu := (trench_drop i hx).antitoneOn
    have h₁ := hu (show (0:ℝ) ∈ Icc 0 0.15 by norm_num) ⟨hr.1,ht⟩ hr.1
    have h₂ := hu ⟨hr.1,ht⟩ (show (0.15:ℝ) ∈ Icc 0 0.15 by norm_num) ht
    rw [trench_M] at h₂
    exact ⟨by linarith [hm.2],h₁.trans_eq hl⟩
  have hm' : r ∈ Icc (0.15:ℝ) 0.4 := ⟨ht,hr.2⟩
  rcases lt_trichotomy 0 (loss x) with h|h|h
  · have hu := (trench_rise i h).monotoneOn
    have h₁ := hu (show (0.15:ℝ) ∈ Icc 0.15 0.4 by norm_num) hm' ht
    have h₂ := hu hm' (show (0.4:ℝ) ∈ Icc 0.15 0.4 by norm_num) hr.2
    rw [trench_M] at h₁
    exact ⟨by linarith [hm.2],by linarith⟩
  · rw [trench_flat i h.symm ht]
    constructor <;> linarith
  have hu := (trench_fall i h).antitoneOn
  have h₁ := hu (show (0.15:ℝ) ∈ Icc 0.15 0.4 by norm_num) hm' ht
  have h₂ := hu hm' (show (0.4:ℝ) ∈ Icc 0.15 0.4 by norm_num) hr.2
  rw [trench_M] at h₁
  exact ⟨by linarith,by linarith [hm.1]⟩

end Climb
