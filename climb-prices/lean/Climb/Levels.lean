import Climb.Knots
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {η t p m : ℝ}
theorem level0 (η p : ℝ) (ht : t ∈ Icc (0:ℝ) 0.1) :
    high η p t = 800 - η*(p+(1-p)*r0 t) := by
  rw [high,core,
    l1 (by linarith [ht.2]),
    l2 (by linarith [ht.2]),
    l3 (by linarith [ht.2]),
    l4 (by linarith [ht.2]),
    l5 (by linarith [ht.2]),
    l6 (by linarith [ht.2]),
    l7 (by linarith [ht.2])]
  ring

theorem level1 (η p : ℝ) (ht : t ∈ Icc (0.1:ℝ) 0.2) :
    high η p t = 800 - η*(1+r1 t) := by
  rw [high,core,
    h0 (by linarith [ht.1]),
    l2 (by linarith [ht.2]),
    l3 (by linarith [ht.2]),
    l4 (by linarith [ht.2]),
    l5 (by linarith [ht.2]),
    l6 (by linarith [ht.2]),
    l7 (by linarith [ht.2])]
  ring

theorem level2 (η p : ℝ) (ht : t ∈ Icc (0.2:ℝ) 0.25) :
    high η p t = 800 - η*(2+r2 t) := by
  rw [high,core,
    h0 (by linarith [ht.1]),
    h1 (by linarith [ht.1]),
    l3 (by linarith [ht.2]),
    l4 (by linarith [ht.2]),
    l5 (by linarith [ht.2]),
    l6 (by linarith [ht.2]),
    l7 (by linarith [ht.2])]
  ring

theorem level3 (η p : ℝ) (ht : t ∈ Icc (0.25:ℝ) 0.35) :
    high η p t = 800 - η*(3+r3 t) := by
  rw [high,core,
    h0 (by linarith [ht.1]),
    h1 (by linarith [ht.1]),
    h2 (by linarith [ht.1]),
    l4 (by linarith [ht.2]),
    l5 (by linarith [ht.2]),
    l6 (by linarith [ht.2]),
    l7 (by linarith [ht.2])]
  ring

theorem level4 (η p : ℝ) (ht : t ∈ Icc (0.35:ℝ) 0.4) :
    high η p t = 800 - η*(4+r4 t) := by
  rw [high,core,
    h0 (by linarith [ht.1]),
    h1 (by linarith [ht.1]),
    h2 (by linarith [ht.1]),
    h3 (by linarith [ht.1]),
    l5 (by linarith [ht.2]),
    l6 (by linarith [ht.2]),
    l7 (by linarith [ht.2])]
  ring

theorem level5 (η p : ℝ) (ht : t ∈ Icc (0.4:ℝ) 0.5) :
    high η p t = 800 - η*(5+r5 t) := by
  rw [high,core,
    h0 (by linarith [ht.1]),
    h1 (by linarith [ht.1]),
    h2 (by linarith [ht.1]),
    h3 (by linarith [ht.1]),
    h4 (by linarith [ht.1]),
    l6 (by linarith [ht.2]),
    l7 (by linarith [ht.2])]
  ring

theorem level6 (η p : ℝ) (ht : t ∈ Icc (0.5:ℝ) 0.75) :
    high η p t = 800 - η*(6+r6 t) := by
  rw [high,core,
    h0 (by linarith [ht.1]),
    h1 (by linarith [ht.1]),
    h2 (by linarith [ht.1]),
    h3 (by linarith [ht.1]),
    h4 (by linarith [ht.1]),
    h5 (by linarith [ht.1]),
    l7 (by linarith [ht.2])]
  ring

theorem level7 (η p : ℝ) (ht : t ∈ Icc (0.75:ℝ) 1) :
    high η p t = 800 - 7*η - (400-7*η)*r7 t := by
  rw [high,core,
    h0 (by linarith [ht.1]),
    h1 (by linarith [ht.1]),
    h2 (by linarith [ht.1]),
    h3 (by linarith [ht.1]),
    h4 (by linarith [ht.1]),
    h5 (by linarith [ht.1]),
    h6 (by linarith [ht.1])]
  ring

theorem high_anti (he : Small η) (hp : p ∈ Ico (0:ℝ) 1) :
    StrictAntiOn (high η p) (Icc 0 1) := by
  have A0 : StrictAntiOn (high η p) (Icc 0 0.1) := by
    intro x hx y hy hxy
    rw [level0 η p hx,level0 η p hy]
    have hl := up0 hx hy hxy
    linarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hl (sub_pos.mpr hp.2)) he.1]
  have A1 : StrictAntiOn (high η p) (Icc 0.1 0.2) := by
    intro x hx y hy hxy
    rw [level1 η p hx,level1 η p hy]
    have hl := up1 hx hy hxy
    linarith [mul_lt_mul_of_pos_left hl he.1]
  have A2 : StrictAntiOn (high η p) (Icc 0.2 0.25) := by
    intro x hx y hy hxy
    rw [level2 η p hx,level2 η p hy]
    have hl := up2 hx hy hxy
    linarith [mul_lt_mul_of_pos_left hl he.1]
  have A3 : StrictAntiOn (high η p) (Icc 0.25 0.35) := by
    intro x hx y hy hxy
    rw [level3 η p hx,level3 η p hy]
    have hl := up3 hx hy hxy
    linarith [mul_lt_mul_of_pos_left hl he.1]
  have A4 : StrictAntiOn (high η p) (Icc 0.35 0.4) := by
    intro x hx y hy hxy
    rw [level4 η p hx,level4 η p hy]
    have hl := up4 hx hy hxy
    linarith [mul_lt_mul_of_pos_left hl he.1]
  have A5 : StrictAntiOn (high η p) (Icc 0.4 0.5) := by
    intro x hx y hy hxy
    rw [level5 η p hx,level5 η p hy]
    have hl := up5 hx hy hxy
    linarith [mul_lt_mul_of_pos_left hl he.1]
  have A6 : StrictAntiOn (high η p) (Icc 0.5 0.75) := by
    intro x hx y hy hxy
    rw [level6 η p hx,level6 η p hy]
    have hl := up6 hx hy hxy
    linarith [mul_lt_mul_of_pos_left hl he.1]
  have A7 : StrictAntiOn (high η p) (Icc 0.75 1) := by
    intro x hx y hy hxy
    rw [level7 η p hx,level7 η p hy]
    have hl := up7 hx hy hxy
    linarith [mul_lt_mul_of_pos_left hl (by linarith [he.2] : 0 < 400-7*η)]
  exact (anti_join (v := 0.75) (by norm_num) (by norm_num)
      (anti_join (v := 0.5) (by norm_num) (by norm_num)
      (anti_join (v := 0.4) (by norm_num) (by norm_num)
      (anti_join (v := 0.35) (by norm_num) (by norm_num)
      (anti_join (v := 0.25) (by norm_num) (by norm_num)
      (anti_join (v := 0.2) (by norm_num) (by norm_num)
      (anti_join (v := 0.1) (by norm_num) (by norm_num)
      A0 A1) A2) A3) A4) A5) A6) A7)

theorem diffR (t : ℝ) : 0 ≤ r1 t-r5 t ∧ r1 t-r5 t ≤ 1 ∧
    0 ≤ r2 t-r4 t ∧ r2 t-r4 t ≤ 1 := by
  have h : r5 t ≤ r1 t := by
    rcases le_total t 0.4 with hh|hh
    · rw [l5 hh]
      exact (b1 _).1
    rw [h1 (by linarith)]
    exact (b5 _).2
  have k : r4 t ≤ r2 t := by
    rcases le_total t 0.35 with hh|hh
    · rw [l4 hh]
      exact (b2 _).1
    rw [h2 (by linarith)]
    exact (b4 _).2
  exact ⟨sub_nonneg.mpr h,by linarith [(b1 t).2,(b5 t).1],sub_nonneg.mpr k,
    by linarith [(b2 t).2,(b4 t).1]⟩

theorem depth_range (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) (t : ℝ) :
    0 ≤ depth η m t ∧ depth η m t ≤ 12+50*η := by
  have ⟨h,k,h',k'⟩ := diffR t
  have ha : 0 ≤ 12-100*η := by linarith [he.2]
  have hb := mul_nonneg he.1.le (by linarith [hm.2] : 0 ≤ 150-100*m)
  unfold depth
  exact ⟨add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb h'),by
    linarith [mul_le_of_le_one_right ha (show (r1 t-r5 t)^2 ≤ 1 by nlinarith),mul_le_of_le_one_right hb k',mul_nonneg he.1.le hm.1]⟩

theorem depth_pos (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) (h : t ∈ Ioo (0.1:ℝ) 0.5) :
    0 < depth η m t := by
  have h₁ : 0 < r1 t := smoothTransition.pos_of_pos
    (div_pos (by linarith [h.1]) (by norm_num))
  have h₂ : r5 t < 1 := smoothTransition.lt_one_of_lt_one (by norm_num;linarith [h.2])
  have hd : r5 t < r1 t := by
    rcases le_total t 0.4 with ht|ht
    · rwa [l5 ht]
    rwa [h1 (by linarith)]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [he.2]) (pow_pos (sub_pos.mpr hd) 2))
    (mul_nonneg (mul_nonneg he.1.le (by linarith [hm.2])) (diffR t).2.2.1)

theorem depth_mono (he : Small η) (hm : m ∈ Icc (0:ℝ) 1) :
    MonotoneOn (depth η m) (Icc 0 0.35) := by
  intro x hx y hy hxy
  rw [depth,depth,l5 (by linarith [hx.2] : x ≤ 0.4),l5 (by linarith [hy.2] : y ≤ 0.4),
    l4 hx.2,l4 hy.2]
  simp only [sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b1 x).1 (mo1 hxy) 2) (by linarith [he.2]))
    (mul_le_mul_of_nonneg_left (mo2 hxy) (mul_nonneg he.1.le (by linarith [hm.2])))

end Climb.Ring
