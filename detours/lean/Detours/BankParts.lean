import Detours.BankSmooth

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L : ℝ → ℝ} {N : Plan} {x y c K z : ℝ}

theorem base_lo (hy : y ≤ 1/64) :
    baseHeight y = 400*S (y/2) + 100*S y := by
  simp [baseHeight,smoothTransition.zero_of_nonpos (by linarith : 64*y-1 ≤ 0)]

theorem base_hi (hy : 1/32 ≤ y) : baseHeight y = 0 := by
  simp [baseHeight,smoothTransition.one_of_one_le (by linarith : 1 ≤ 64*y-1)]

theorem base_nn (y : ℝ) : 0 ≤ baseHeight y := mul_nonneg
  (sub_nonneg.mpr (smoothTransition.le_one _))
  (add_nonneg (mul_nonneg (by norm_num) (smoothTransition.nonneg _))
    (mul_nonneg (by norm_num) (smoothTransition.nonneg _)))

theorem base_gt (hy : y ∈ Ioc (0:ℝ) (1/64)) : 0 < baseHeight y := by
  rw [base_lo hy.2]
  linarith [smoothTransition.nonneg (y/2),smoothTransition.pos_of_pos hy.1]

theorem rest_lo (hy : y ≤ 1/64) : rest y = 300*S (4*y) := by
  rw [rest,extra,base_lo hy,smoothTransition.zero_of_nonpos (by linarith : y-1 ≤ 0)]
  ring

theorem shelf (hy : y ∈ Icc (0:ℝ) (1/64)) :
    foot y + baseHeight y = 400+100*S y := by
  rw [ground_right hy.1,base_lo hy.2];ring

theorem rest_gt (hy : y ∈ Ioc (0:ℝ) (1/32)) : 0 < rest y := by
  have hb := mul_nonneg (smoothTransition.nonneg (64*y-1)) (show
    0 ≤ 400*S (y/2)+100*S y by linarith [smoothTransition.nonneg (y/2),smoothTransition.nonneg y])
  rw [rest,extra,baseHeight,smoothTransition.zero_of_nonpos (by linarith [hy.2] : y-1 ≤ 0)]
  linarith [smoothTransition.pos_of_pos (show 0 < 4*y by linarith [hy.1])]

theorem plain_left (N : Plan) (L : ℝ → ℝ) (x : ℝ) (hy : y ≤ 0) :
    plain N L (x,y) = raw 0 (x,y) := by
  simp [plain,profile,raw,extra_off hy,rest,base_lo (show y ≤ 1/64 by linarith),
    smoothTransition.zero_of_nonpos hy,smoothTransition.zero_of_nonpos (show y/2 ≤ 0 by linarith)]

theorem plain_right (N : Plan) (L : ℝ → ℝ) (x : ℝ) (hy : 1/32 ≤ y) :
    plain N L (x,y) = raw 0 (x,y) := by
  simp [plain,profile,raw,rest,base_hi hy,wmax _ (show 1/64 ≤ y by linarith),
    swing_zero _ (show 1/128 ≤ y by linarith),top,narrow,bump,east]

theorem right_eq (N : Plan) (L : ℝ → ℝ) (x : ℝ) (hy : 0 ≤ y) :
    plain N L (x,y) = taper x * (foot y + profile L y (swing N y) x) := by
  simp [plain,factor,smoothTransition.zero_of_nonpos (neg_nonpos.mpr hy)]

theorem top_bound (hL : Slider L) (N : Plan) (hy : y ≤ 1/32) :
    |top L y (swing N y)| ≤ Descent.amplitude := by
  have ht := hL.range y
  rw [small_top L _ hy,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (swing_bound _ _)

theorem profile_bound (L : ℝ → ℝ) (c x : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/32)) :
    0 ≤ profile L y c x ∧ profile L y c x ≤ extra y := by
  have hb : 0 ≤ broad c x ∧ broad c x ≤ 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have ht : 0 ≤ narrow (width y c) (top L y c) x ∧ narrow (width y c) (top L y c) x ≤ 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  constructor
  · exact add_nonneg (mul_nonneg (base_nn y) hb.1) (mul_nonneg (rest_gt hy).le ht.1)
  apply le_trans (add_le_add (mul_le_of_le_one_right (base_nn y) hb.2)
    (mul_le_of_le_one_right (rest_gt hy).le ht.2))
  unfold rest;linarith

theorem plain_max (N : Plan) (L : ℝ → ℝ) (x : ℝ) (hy : y ∈ strip) :
    plain N L (x,y) ≤ level y := by
  rcases le_or_gt y 0 with h|h
  · rw [plain_left _ _ _ h];exact below _ _ hy
  rcases le_or_gt (1/32) y with h'|h'
  · rw [plain_right _ _ _ h'];exact below _ _ hy
  have hv := profile_bound L (swing N y) x ⟨h,h'.le⟩
  rw [right_eq _ _ _ h.le]
  exact (mul_le_of_le_one_left (add_nonneg (foot_nonneg hy) hv.1)
    (show taper x ≤ 1 from smoothTransition.le_one _)).trans (add_le_add le_rfl hv.2)

theorem profile_in (hL : Slider L) (hy : y ≤ 1/32)
    (h : profile L y (swing N y) x ≠ 0) : |x| ≤ 3/16 := by
  by_contra! ht
  have hs : broad (swing N y) x = 0 := by
    by_contra he
    have hv := swing_bound N y
    unfold Descent.amplitude at hv
    linarith [abs_sub_abs_le_abs_sub x (swing N y),broad_in he]
  have hu : narrow (width y (swing N y)) (top L y (swing N y)) x = 0 := by
    by_contra he
    have hv := top_bound hL N hy
    unfold Descent.amplitude at hv
    linarith [abs_sub_abs_le_abs_sub x (top L y (swing N y)),inside_width (wmin _ _) he]
  exact h (by rw [profile,hs,hu];ring)

end Bank
end Detours
