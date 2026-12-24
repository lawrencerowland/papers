import Paired.Arms

/-! The entire boundary is at height zero. Orthographic side views agree.
The row maximum at the spine is strict for every interior row. -/
noncomputable section
open Set Real TwoSummits
namespace Paired

variable {x y p h : ℝ}

theorem taper_full (hx : |x| ≤ 8/5) : taper x = 1 := by
  apply smoothTransition.one_of_one_le
  nlinarith [sq_abs x,abs_nonneg x]

theorem taper_nonneg (x : ℝ) : 0 ≤ taper x := smoothTransition.nonneg _

theorem cross_factor (hx : x ∈ strip) (hp : |p| ≤ 1) : 71/80 ≤ 1-(x-p)^2/80 := by
  have ha := abs_le.mp hp
  have hm : -3 ≤ x-p := by linarith [hx.1]
  have hn : x-p ≤ 3 := by linarith [hx.2]
  nlinarith

theorem row_positive (deep : Bool) (hy : y ∈ Ioo (-2:ℝ) 2) : 0 < row deep y := by
  rcases le_total y (-1) with h|h
  · rw [← start_zero deep]
    exact first_ascent deep (by norm_num) ⟨hy.1.le,h⟩ hy.1
  rcases le_total 1 y with h'|h'
  · rw [← finish_zero deep]
    exact last_descent deep ⟨h',hy.2.le⟩ (by norm_num) hy.2
  have hm : 0 < row deep 0 := by rw [pass_level]; exact pass_pos deep
  rcases le_total y 0 with hn|hn
  · exact hm.trans_le ((descent deep).antitoneOn ⟨h,hn⟩ (by norm_num) hn)
  exact hm.trans_le ((ascent deep).monotoneOn (by norm_num) ⟨hn,h'⟩ hn)

theorem row_nonneg (deep : Bool) (hy : y ∈ strip) : 0 ≤ row deep y := by
  rcases hy.1.eq_or_lt with h|h
  · rw [← h,start_zero]
  rcases hy.2.eq_or_lt with h'|h'
  · rw [h',finish_zero]
  exact (row_positive deep ⟨h,h'⟩).le

theorem rim (deep : Bool) (hs : x = -2 ∨ x = 2 ∨ y = -2 ∨ y = 2) :
    height deep x y = 0 := by
  have hz {z : ℝ} (h : z^2 = 4) : taper z = 0 :=
    smoothTransition.zero_of_nonpos (by rw [h];norm_num)
  rcases hs with rfl|rfl|rfl|rfl
  · rw [height,colHeight,hz (by norm_num),zero_mul]
  · rw [height,colHeight,hz (by norm_num),zero_mul]
  · simp [height,colHeight]
  · simp [height,colHeight]

theorem interior (deep : Bool) (hx : x ∈ Ioo (-2:ℝ) 2) (hy : y ∈ Ioo (-2:ℝ) 2) :
    0 < height deep x y := by
  have hp : 0 < taper x := smoothTransition.pos_of_pos (by nlinarith [hx.1,hx.2])
  have hk := cross_factor (show x ∈ strip from ⟨hx.1.le,hx.2.le⟩)
    (spine_range (show y ∈ strip from ⟨hy.1.le,hy.2.le⟩))
  exact mul_pos hp (mul_pos (row_positive deep hy) (by linarith))

theorem on_spine (deep : Bool) (hy : y ∈ strip) :
    height deep (spine y) y = row deep y := by
  unfold height colHeight
  rw [taper_full (by linarith [spine_range hy] : |spine y| ≤ 8/5)]
  ring

theorem below_row (deep : Bool) (hx : x ∈ strip) (hy : y ∈ strip) :
    height deep x y ≤ row deep y := by
  have hh := row_nonneg deep hy
  have hn : 0 ≤ 1-(x-spine y)^2/80 := by linarith [cross_factor hx (spine_range hy)]
  unfold height colHeight
  refine le_trans (mul_le_of_le_one_left (mul_nonneg hh hn)
    (show taper x ≤ 1 from smoothTransition.le_one _)) ?_
  exact mul_le_of_le_one_right hh (by linarith [sq_nonneg (x-spine y)])

theorem profile_ineq (hx : x ∈ strip) (hp : |p| ≤ 1) (hh : h ≤ 720 + 80*|p|) :
    h * (1-(x-p)^2/80) ≤ 800 - 10*(|x|-1)^2 := by
  have hw := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 1-(x-p)^2/80 by linarith [cross_factor hx hp])
  have hu := mul_le_mul_of_nonneg_left (cross_factor hx hp) (sub_nonneg.mpr hp)
  have hxp : x*p ≤ |x| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hp)
  have hq : (|x|-1)^2 ≤ (x-p)^2 + 2*(1-|p|) := by
    nlinarith [sq_abs x,sq_abs p,sq_nonneg (1-|p|)]
  linarith

theorem skyline (deep : Bool) (hx : x ∈ strip) :
    IsGreatest (height deep x '' strip) (profile x) := by
  constructor
  · rcases le_total 0 x with h|h
    · refine ⟨1,by norm_num [strip],?_⟩
      simp only [profile,height,colHeight,abs_of_nonneg h,second_top,right_spine]
      ring
    · refine ⟨-1,by norm_num [strip],?_⟩
      simp only [profile,height,colHeight,abs_of_nonpos h,first_top,left_spine]
      ring
  rintro _ ⟨y,hy,rfl⟩
  exact mul_le_mul_of_nonneg_left (profile_ineq hx (spine_range hy) (coupled deep hy))
    (taper_nonneg x)

theorem row_ceiling (deep : Bool) (hy : y ∈ strip) : row deep y ≤ 800 := by
  linarith [coupled deep hy,spine_range hy]

theorem ceiling (deep : Bool) (hx : x ∈ strip) (hy : y ∈ strip) :
    height deep x y ≤ 800 :=
  (below_row deep hx hy).trans (row_ceiling deep hy)

theorem taper_towards (x : ℝ) (hp : |p| ≤ 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    taper x ≤ taper ((1-t)*x+t*p) := by
  let u := (1-t)*x+t*p
  have hu : |u| ≤ (1-t)*|x|+t*|p| := by
    unfold u
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr ht.2),abs_of_pos ht.1]
  have h₁ := mul_le_mul_of_nonneg_left hp ht.1.le
  rcases le_total |x| 1 with hx|hx
  · rw [taper_full (x := u) (by linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2.le)])]
    exact smoothTransition.le_one _
  have hw : |u| ≤ |x| := by linarith [mul_le_mul_of_nonneg_left hx ht.1.le]
  have hq : u^2 ≤ x^2 := by nlinarith [sq_abs u,sq_abs x,abs_nonneg u]
  exact smoothTransition.monotone (by unfold u at hq; linarith)

/-- A strict improvement on moving part way to the crest of an interior row. -/
theorem improves (deep : Bool) (hx : x ∈ strip) (hy : y ∈ Ioo (-2:ℝ) 2)
    (hn : x ≠ spine y) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    height deep x y < height deep ((1-t)*x+t*spine y) y := by
  have hy' : y ∈ strip := ⟨hy.1.le,hy.2.le⟩
  have hp := spine_range hy'
  have hh := row_positive deep hy
  have hnq : 0 < 1-(1-t)^2 := by nlinarith [ht.1,ht.2]
  have hq := mul_pos hnq (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  have hu := abs_le.mp hp
  have hu' : (1-t)*x+t*spine y ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hu.1 ht.1.le,mul_le_mul_of_nonneg_left hu.2 ht.1.le,ht.1]
  have hpu : 0 < taper ((1-t)*x+t*spine y) :=
    smoothTransition.pos_of_pos (by nlinarith [hu'.1,hu'.2])
  unfold height colHeight
  have hk : 0 ≤ 1-(x-spine y)^2/80 := by linarith [cross_factor hx hp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (taper_towards x hp ht)
    (mul_nonneg hh.le hk)) ?_
  apply mul_lt_mul_of_pos_left _ hpu
  apply mul_lt_mul_of_pos_left _ hh
  linarith

theorem inner_at_max (deep : Bool) (hx : x ∈ strip) (hy : y ∈ strip)
    (hm : IsLocalMaxOn (Function.uncurry (height deep)) (strip ×ˢ strip) (x,y)) :
    y ∈ Ioo (-2:ℝ) 2 := by
  have inner {u t : ℝ} (hu : u ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*u ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2.le),ht.1]
  obtain ⟨t,ht,hle⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => ⟨Ioo_subset_Icc_self (inner hx hu),
      Ioo_subset_Icc_self (inner hy hu)⟩)
  have hp : 0 < height deep x y := (interior deep (inner hx ht) (inner hy ht)).trans_le hle
  rcases hy.1.eq_or_lt with h|h
  · exact (hp.ne' (rim deep (Or.inr (Or.inr (Or.inl h.symm))))).elim
  rcases hy.2.eq_or_lt with h'|h'
  · exact (hp.ne' (rim deep (Or.inr (Or.inr (Or.inr h'))))).elim
  exact ⟨h,h'⟩

theorem spine_at_max (deep : Bool) (hx : x ∈ strip) (hy : y ∈ strip)
    (hm : IsLocalMaxOn (Function.uncurry (height deep)) (strip ×ˢ strip) (x,y)) :
    x = spine y := by
  obtain ⟨_,ht,hle⟩ := nearby hm (fun t => ((1-t)*x+t*spine y,y))
    (by fun_prop) (by simp) (fun _ hu => ⟨blend_mem hx (spine_mem hy) hu,hy⟩)
  by_contra hn
  exact (improves deep hx (inner_at_max deep hx hy hm) hn ht).not_ge hle

theorem at_peak (deep : Bool) (hy : y ∈ strip)
    (hm : IsLocalMaxOn (Function.uncurry (height deep)) (strip ×ˢ strip) (spine y,y)) :
    y = -1 ∨ y = 1 := by
  have step (z : ℝ) (hz : z ∈ strip) :
      ∃ t ∈ Ioo (0:ℝ) 1, row deep ((1-t)*y+t*z) ≤ row deep y := by
    have hh := spine_smooth.continuous
    obtain ⟨t,ht,hle⟩ := nearby hm (fun t => (spine ((1-t)*y+t*z),(1-t)*y+t*z))
      (by fun_prop) (by simp) (fun _ hu =>
        ⟨spine_mem (blend_mem hy hz hu),blend_mem hy hz hu⟩)
    refine ⟨t,ht,?_⟩
    rw [← on_spine deep (blend_mem hy hz ht),← on_spine deep hy]
    exact hle
  rcases le_total y 0 with h|h
  · left
    obtain ⟨t,ht,hle⟩ := step (-1) (by norm_num [strip])
    have ha := blend_mem hy (show (-1:ℝ) ∈ strip by norm_num [strip]) ht
    rcases lt_trichotomy y (-1) with hs|hs|hs
    · exact ((first_ascent deep ⟨hy.1,hs.le⟩ ⟨ha.1,by nlinarith [ht.2]⟩
        (by nlinarith [ht.1])).not_ge hle).elim
    · exact hs
    · exact ((descent deep ⟨by nlinarith [ht.2],by nlinarith [ht.1,ht.2]⟩ ⟨hs.le,h⟩
        (by nlinarith [ht.1])).not_ge hle).elim
  right
  obtain ⟨t,ht,hle⟩ := step 1 (by norm_num [strip])
  have ha := blend_mem hy (show (1:ℝ) ∈ strip by norm_num [strip]) ht
  rcases lt_trichotomy y 1 with hs|hs|hs
  · exact ((ascent deep ⟨h,hs.le⟩ ⟨by nlinarith [ht.1,ht.2],by nlinarith [ht.2]⟩
      (by nlinarith [ht.1])).not_ge hle).elim
  · exact hs
  · exact ((last_descent deep ⟨by nlinarith [ht.2],ha.2⟩ ⟨hs.le,hy.2⟩
      (by nlinarith [ht.1])).not_ge hle).elim

@[simp] theorem left_peak (deep : Bool) : height deep (-1) (-1) = 800 := by
  simpa using on_spine deep (show (-1:ℝ) ∈ strip by norm_num [strip])

@[simp] theorem right_peak (deep : Bool) : height deep 1 1 = 800 := by
  simpa using on_spine deep (show (1:ℝ) ∈ strip by norm_num [strip])

theorem only_two (deep : Bool) (hx : x ∈ strip) (hy : y ∈ strip) :
    IsLocalMaxOn (Function.uncurry (height deep)) (strip ×ˢ strip) (x,y) ↔
      (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1) := by
  constructor
  · intro hm
    have he := spine_at_max deep hx hy hm
    subst x
    rcases at_peak deep hy hm with rfl|rfl <;> simp
  intro hp
  have hh : height deep x y = 800 := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  apply IsMaxOn.localize
  rw [isMaxOn_iff]
  rintro ⟨a,b⟩ hb
  change height deep a b ≤ height deep x y
  rw [hh]
  exact ceiling deep hb.1 hb.2

theorem highest (deep : Bool) (hx : x ∈ strip) (hy : y ∈ strip) :
    height deep x y = 800 ↔ (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1) := by
  constructor
  · intro hh
    apply (only_two deep hx hy).mp
    apply IsMaxOn.localize
    rw [isMaxOn_iff]
    rintro ⟨a,b⟩ hb
    change height deep a b ≤ height deep x y
    rw [hh]
    exact ceiling deep hb.1 hb.2
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

end Paired
