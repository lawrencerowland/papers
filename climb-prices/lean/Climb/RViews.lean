import Climb.Swap
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

open Water Water.Spiral Water.Wrap

theorem fence (he : Small η) (k u b c) (hu : |u| ≤ 1) (hx : |x| ≤ 1.6)
    (hy : |y| ≤ 0.5) (hw : |x| = 1.6 ∨ |y| = 0.5) :
    chart k b η u x y = chart k c η u x y ∧ 799.78 ≤ chart k b η u x y := by
  have hh : |y-1| ≤ 1.6 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
  have ht := box_border hw
  have hx' : x ∈ strip := ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  rw [chart_free k b η u hx hh (.inr ht),chart_free k c η u hx hh (.inr ht)]
  exact ⟨rfl,by linarith [near_top he (mark_range hu hx') (box_le hx hy),he.2]⟩

theorem lower_wall (he : Small η) (k i j) (w : ℂ) (hw : wall (-1.5) (-0.5) w = 0) :
    profile3D (land k η i) w = profile3D (land k η j) w ∧ 799.78 ≤ profile3D (land k η i) w := by
  obtain ⟨hx,hy,hb⟩ := wall_cases hw
  have hh : w.im ≤ 0 := by linarith [hy.2]
  change land k η i (w.re,w.im) = land k η j (w.re,w.im) ∧ 799.78 ≤ land k η i (w.re,w.im)
  rw [south _ _ _ _ hh,south _ _ _ _ hh]
  apply fence he _ _ _ _ okN hx (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  rcases hb with h|h|h
  · exact Or.inl h
  · right;rw [h];norm_num
  right;rw [h];norm_num

theorem upper_wall (he : Small η) (k i j) (w : ℂ) (hw : wall 0.5 1.5 w = 0) :
    profile3D (land k η i) w = profile3D (land k η j) w ∧ 799.78 ≤ profile3D (land k η i) w := by
  obtain ⟨hx,hy,hb⟩ := wall_cases hw
  have hh : 0 ≤ w.im := by linarith [hy.1]
  change land k η i (w.re,w.im) = land k η j (w.re,w.im) ∧ 799.78 ≤ land k η i (w.re,w.im)
  rw [north _ _ _ _ hh,north _ _ _ _ hh]
  apply fence he _ _ _ _ okP hx (abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩)
  rcases hb with h|h|h
  · exact Or.inl h
  · right;rw [h];norm_num
  right;rw [h];norm_num

theorem shield (he : Small η) (k i j) :
    Shield box 800 1 (profile3D (land k η i)) (profile3D (land k η j)) := by
  refine ⟨zero_lt_one,?_⟩
  intro z hz hn
  obtain ⟨hs,hh⟩ := patches he (show land k η i (z.re,z.im) ≠ land k η j (z.re,z.im) from hn)
  have hu (a) : profile3D (land k η a) z ≤ 789 := (hh a).2.trans (by linarith [he.2])
  have hm := max_le (hu i) (hu j)
  rcases hs with ⟨_,hx,hv,hy,_⟩|⟨_,hx,hv,hy,_⟩
  · exact screen (a := -1.5) (b := -0.5) hz hm (by norm_num) (by norm_num)
      (max_lt (by linarith) (max_lt (by linarith) (by linarith))) (lower_wall he k i j)
  exact screen (a := 0.5) (b := 1.5) hz hm (by norm_num) (by norm_num)
    (max_lt (by linarith) (max_lt (by linarith) (by linarith))) (upper_wall he k i j)

theorem images (he : Small η) (k i j) :
    SameImages box 800 1 (profile3D (land k η i)) (profile3D (land k η j)) := by
  have H (a : Bool) : ∀ z ∈ box, 0 ≤ profile3D (land k η a) z := by
    intro z hz
    by_cases hi : xy z ∈ Sard.inner
    · exact (inside k a he hi).1.le
    exact (rim k η a (show xy z ∈ frame from hz) hi).ge
  exact (shield he k i j).images box_convex box_bound (H i) (H j)

theorem dry_same (he : Small η) (k i j) {a : ℝ} (ha : a ≤ 400) :
    Water.Detour.dry (land k η i) a = Water.Detour.dry (land k η j) a := by
  ext p
  have hh := congrArg (fun t : ℝ => a ≤ t) (clip_same he k i j p)
  simp only [le_min_iff,and_iff_left ha] at hh
  exact and_congr_right fun _ => Iff.of_eq hh

end Climb.Ring
