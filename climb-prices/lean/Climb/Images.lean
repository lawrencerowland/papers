import Climb.Screen
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


open Water Water.Spiral Water.Wrap

variable {x r : ℝ}

theorem pier (i j : Bool) (h : |x| = 1.6) (hr : r ∈ Icc (0:ℝ) 0.4) :
    trench i x r = trench j x r ∧ 799.78 ≤ trench i x r := by
  have hx : x ∈ strip := ⟨by linarith [(abs_le.mp h.le).1],by linarith [(abs_le.mp h.le).2]⟩
  have hl : loss x < 0 := by
    have hh : x ≤ -1.6 ∨ 1.5 ≤ x := by
      rcases le_total 0 x with hp|hp
      · rw [abs_of_nonneg hp] at h
        right; linarith
      rw [abs_of_nonpos hp] at h
      left; linarith
    rw [loss_edge hh]
    norm_num
  constructor
  · simp only [trench,off_of_le i hl.le,off_of_le j hl.le]
  have hh : StrictAntiOn (trench i x) (Icc 0 0.4) :=
    anti_join (v := 0.15) (by norm_num) (by norm_num) (trench_drop i hx) (trench_fall i hl)
  have hb := hh.antitoneOn hr (by norm_num : (0.4:ℝ) ∈ Icc 0 0.4) hr.2
  rw [trench_R i x le_rfl] at hb
  exact (base_bounds hx).1.trans hb

theorem wall_south (i j : Bool) (w : ℂ) (hw : wall (-0.9) (-0.5) w = 0) :
    profile3D (hill i) w = profile3D (hill j) w ∧ 799.78 ≤ profile3D (hill i) w := by
  obtain ⟨hx,hy,hb⟩ := wall_cases hw
  have hx' : w.re ∈ strip := ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  change edge w.re * raw i w.re w.im = edge w.re * raw j w.re w.im ∧
    799.78 ≤ edge w.re * raw i w.re w.im
  simp only [edge_one hx,one_mul]
  rcases hb with h|h|h
  · rw [row2 i w.re hy,row2 j w.re hy]
    exact pier i j h ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · rw [h,at1R,at1R]
    norm_num
  rw [h,at3L,at3L]
  exact ⟨rfl,(base_bounds hx').1⟩

theorem wall_north (i j : Bool) (w : ℂ) (hw : wall 1.35 1.75 w = 0) :
    profile3D (hill i) w = profile3D (hill j) w ∧ 799.78 ≤ profile3D (hill i) w := by
  obtain ⟨hx,hy,hb⟩ := wall_cases hw
  have hx' : w.re ∈ strip := ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  change edge w.re * raw i w.re w.im = edge w.re * raw j w.re w.im ∧
    799.78 ≤ edge w.re * raw i w.re w.im
  simp only [edge_one hx,one_mul]
  rcases hb with h|h|h
  · rw [row6 i w.re hy,row6 j w.re hy]
    exact pier (!i) (!j) h ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · rw [h,at5R,at5R]
    norm_num
  rw [h,at7L,at7L]
  exact ⟨rfl,(base_bounds hx').1⟩

theorem shield (i j : Bool) : Shield box 800 1 (profile3D (hill i)) (profile3D (hill j)) := by
  refine ⟨zero_lt_one,?_⟩
  intro z hz hn
  obtain ⟨hx,hy,hh⟩ := changes (show hill i (z.re,z.im) ≠ hill j (z.re,z.im) from hn)
  have hm : max (profile3D (hill i) z) (profile3D (hill j) z) ≤ 789 :=
    max_le (hh i).2.le (hh j).2.le
  have hx' : |z.re| < 1.6 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rcases hy with hy|hy
  · exact screen (a := -0.9) (b := -0.5) hz hm (by norm_num) (by norm_num)
      (max_lt (by linarith) (max_lt (by linarith [hy.1]) (by linarith [hy.2]))) (wall_south i j)
  exact screen (a := 1.35) (b := 1.75) hz hm (by norm_num) (by norm_num)
    (max_lt (by linarith) (max_lt (by linarith [hy.1]) (by linarith [hy.2]))) (wall_north i j)

theorem images (i j : Bool) : SameImages box 800 1 (profile3D (hill i)) (profile3D (hill j)) := by
  have H (k : Bool) : ∀ z ∈ box, 0 ≤ profile3D (hill k) z := by
    intro z hz
    by_cases he : xy z ∈ Sard.inner
    · exact (pos k he).le
    exact (rim k (show xy z ∈ frame from hz) he).ge
  exact (shield i j).images box_convex box_bound (H i) (H j)

end Climb
