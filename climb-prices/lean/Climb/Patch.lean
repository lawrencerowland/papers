import Climb.Peaks
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}

variable {c j : Bool}

def Patch (x y : ℝ) :=
  |x| < 0.05 ∧ y < -(1/15) ∧ -0.5 < y ∧ long y ∈ Ioo (0.2:ℝ) 0.4

theorem patch_of_ne (h : chart k b η u x y ≠ chart k c η u x y) : Patch x y := by
  have he : 0.2 < layer x y ∧ layer x y < 0.4 := by
    by_contra hn
    apply h
    rcases le_or_gt (layer x y) 0.2 with hh|hh
    · simp only [chart,zone,raw,depth,l2 hh,l4 (by linarith : layer x y ≤ 0.35),
        sub_self,mul_zero]
    have hr : 0.4 ≤ layer x y := le_of_not_gt (fun hl => hn ⟨hh,hl⟩)
    simp only [chart,zone,raw,depth_finish _ _ hr]
  have hx : |x| < 0.05 := by
    by_contra! hx
    apply h
    simp only [chart,zone,raw,lift_off _ hx]
  have hy : y < 0 := by
    by_contra! hy
    apply h
    simp only [chart,zone,raw,lift_front _ _ hy]
  have hl := layer_start (by linarith : |x| ≤ 1.2) (by linarith [he.1] : 0.1 ≤ layer x y)
  have hm : |y| < 0.5 := by
    by_contra! hk
    have hv := long_shift (y := 0.5) (Y := y) (by rw [abs_of_pos (by norm_num)];exact hk)
    linarith [long_half,long_le x y,he.2]
  rw [layer_mid (by linarith : |x| ≤ 1.2)] at he
  rw [abs_of_neg hy] at hl hm
  exact ⟨hx,by linarith,by linarith,he⟩

theorem patch_eval (k b η u) (h : Patch x y) :
    chart k b η u x y = high η 0 (long y) -
      (12-100*η + η*(150-100*lift b x y)*(r2 (long y)-r4 (long y))) := by
  obtain ⟨hx,hy,_,hl⟩ := h
  have he := layer_mid (by linarith : |x| ≤ 1.2) y
  rw [at_floor _ _ _ _ (by linarith [hl.2] : layer x y ≤ 0.4)
    (back _ _ _ (by linarith)),he,high_same _ _ 0 (by linarith [hl.1]),
    depth_shift _ _ ⟨hl.1.le,hl.2.le⟩]

theorem patch_bounds (he : Small η) (k b u) (h : Patch x y) :
    780 < chart k b η u x y ∧ chart k b η u x y ≤ 788+100*η := by
  have ht := h.2.2.2
  rw [patch_eval _ _ _ _ h,← depth_shift η (lift b x y) ⟨ht.1.le,ht.2.le⟩]
  have hp : (0:ℝ) ∈ Ico 0 1 := by norm_num
  constructor
  · linarith [near_top he hp (show long y ≤ 0.75 by linarith [ht.2]),
      (depth_range he (lift_range b x y) (long y)).2,he.2]
  rw [depth_shift _ _ ⟨ht.1.le,ht.2.le⟩]
  have hd := mul_nonneg (mul_nonneg he.1.le
    (show 0 ≤ 150-100*lift b x y by linarith [(lift_range b x y).2])) (diffR (long y)).2.2.1
  linarith [(high_range he hp (long y)).2]

theorem patch_size (he : Small η) (k b c u) (x y) :
    |chart k b η u x y - chart k c η u x y| ≤ 100*η := by
  by_cases h : chart k b η u x y = chart k c η u x y
  · rw [h,sub_self,abs_zero]
    linarith [he.1]
  have hp := patch_of_ne h
  rw [patch_eval _ _ _ _ hp,patch_eval _ _ _ _ hp,
    show ∀ a s t : ℝ, (a-(12-100*η+η*(150-100*s)*t)) -
      (a-(12-100*η+η*(150-100*lift c x y)*t)) = 100*η*((s-lift c x y)*t)
      from fun _ _ _ => by ring,abs_mul,abs_of_pos (by linarith [he.1] : 0 < 100*η)]
  apply mul_le_of_le_one_right (by linarith [he.1])
  rw [abs_mul]
  obtain ⟨h₁,h₂⟩ := lift_range b x y
  obtain ⟨h₃,h₄⟩ := lift_range c x y
  obtain ⟨_,_,h₅,h₆⟩ := diffR (long y)
  exact mul_le_one₀ (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
    (by rwa [abs_of_nonneg h₅])

theorem small_change (he : Small η) (k i j) (p : Plane) :
    |land k η i p - land k η j p| ≤ 100*η := by
  obtain ⟨x,y⟩ := p
  rcases le_total y 0 with h|h
  · rw [south _ _ _ _ h,south _ _ _ _ h]
    exact patch_size he ..
  rw [north _ _ _ _ h,north _ _ _ _ h]
  exact patch_size he ..

theorem patches (he : Small η) (h : land k η i (x,y) ≠ land k η j (x,y)) :
    ((y ≤ 0 ∧ Patch x (1+y)) ∨ (0 ≤ y ∧ Patch x (1-y))) ∧
      ∀ a : Bool, 780 < land k η a (x,y) ∧ land k η a (x,y) ≤ 788+100*η := by
  rcases le_total y 0 with hy|hy
  · rw [south _ _ _ _ hy,south _ _ _ _ hy] at h
    have hp := patch_of_ne h
    refine ⟨Or.inl ⟨hy,hp⟩,fun a => ?_⟩
    rw [south _ _ _ _ hy]
    exact patch_bounds he _ _ _ hp
  rw [north _ _ _ _ hy,north _ _ _ _ hy] at h
  have hp := patch_of_ne h
  refine ⟨Or.inr ⟨hy,hp⟩,fun a => ?_⟩
  rw [north _ _ _ _ hy]
  exact patch_bounds he _ _ _ hp

theorem clip_same (he : Small η) (k i j) (p : Plane) :
    min (land k η i p) 400 = min (land k η j p) 400 := by
  obtain ⟨x,y⟩ := p
  by_cases h : land k η i (x,y) = land k η j (x,y)
  · rw [h]
  have hh := (patches he h).2
  rw [min_eq_right (by linarith [(hh i).1] : 400 ≤ land k η i (x,y)),
    min_eq_right (by linarith [(hh j).1] : 400 ≤ land k η j (x,y))]

end Climb.Ring
