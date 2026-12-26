import Water.Altitude

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

open Spiral
variable {S : Set ℝ} (B : Layout S) (s v : S) {x y : ℝ}

theorem mid_equal (he : |y-1| = 1/3) : B.R s y = limit B := by
  rw [B.middle s he.le,← Slide.hilltop_even,he]
  rfl

theorem middle_high (he : |y-1| ≤ 51/200) : height B ≤ B.R s y := by
  rw [B.middle s (by linarith : |y-1| ≤ 1/3)]
  unfold height Slide.hilltop
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (by nlinarith [sq_abs (y-1),abs_nonneg (y-1)])) (sub_nonneg.mpr B.hM.le))

theorem old_low (hy : y ∈ Icc B.a B.d) (ha : active y) : B.R s y ≤ limit B := by
  have h0 : B.R s B.a = B.M := end_at (B.part_slope s) B.start
  rcases lt_abs.mp ha.2 with h|h
  · apply le_trans _ (mid_equal B s (y := 4/3) (by norm_num)).le
    exact (B.last_arm s).antitoneOn (by norm_num)
      ⟨by linarith,by linarith [ha.1.2]⟩ (by linarith)
  rcases le_total y (B.b s) with h1|h1
  · exact ((B.falling s).antitoneOn ⟨B.start.le,B.ab s⟩
      ⟨B.start.le.trans hy.1,h1⟩ hy.1).trans (h0.trans_le (limit_ge B))
  apply le_trans _ (mid_equal B s (y := 2/3) (by norm_num)).le
  exact (B.rising s).monotoneOn ⟨h1,by linarith⟩
    ⟨by linarith,by norm_num⟩ (by linarith)

def scene (z : ℂ) := bent B s twist (xy z)

theorem region {z : ℂ} (hz : z ∈ box) (hn : scene B s z ≠ scene B v z) :
    (‖z-axle (2/5)‖ < 69/200 ∨ ‖z-axle (8/5)‖ < 69/200) ∧
      max (scene B s z) (scene B v z) ≤ limit B := by
  obtain ⟨hfix,hx,hy,ha⟩ := bent_region B s v twist_core (show xy z ∈ frame from hz) hn
  have h := in_one_core hx ha
  change ‖xy.symm (xy z)-axle (2/5)‖ < 69/200 ∨
    ‖xy.symm (xy z)-axle (8/5)‖ < 69/200 at h
  rw [xy.symm_apply_apply] at h
  have hz' : xy z ∈ strip ×ˢ strip := square_eq.symm ▸ (show xy z ∈ frame from hz)
  refine ⟨h,?_⟩
  unfold scene bent
  rw [Function.comp_apply,Function.comp_apply,hfix]
  exact max_le ((ceiling B s hz'.1 hz'.2).trans (old_low B s hy ha))
    ((ceiling B v hz'.1 hz'.2).trans (old_low B v hy ha))

theorem axial_high (hy : |y-1| ∈ Icc (1/4:ℝ) (51/200)) :
    narrow B s (xy (axle y)) = B.R s y ∧ height B ≤ B.R s y := by
  have hb := abs_le.mp hy.2
  have hx := track_off (y := y) (by linarith) hy.1
  have he := narrow_crest B s (y := y)
    (show y ∈ strip from ⟨by linarith,by linarith⟩)
  rw [hx] at he
  exact ⟨he,middle_high B s hy.2⟩

theorem rail {z : ℂ} (he : twist.map (xy z) = xy (axle y))
    (hy : |y-1| ∈ Icc (1/4:ℝ) (51/200)) :
    scene B s z = scene B v z ∧ height B ≤ scene B s z ∧
      limit B + margin B * (2*(7/20)) ≤ scene B s z := by
  have hv := axial_high B v hy
  have hs := axial_high B s hy
  have ht : |y-1| ≤ 1/3 := by linarith [hy.2]
  simp only [scene,bent,Function.comp_apply,he,hs.1,hv.1]
  refine ⟨(B.middle s ht).trans (B.middle v ht).symm,hs.2,?_⟩
  have hg := gap B
  unfold margin at *
  linarith [hs.2]

theorem up_axis (a r : ℝ) : axle a + (r:ℂ)*Complex.I = axle (a+r) := by
  apply Complex.ext <;> simp

theorem down_axis (a r : ℝ) : axle a + (r:ℂ)*(-Complex.I) = axle (a-r) := by
  apply Complex.ext <;> simp [sub_eq_add_neg]

theorem shield : Shield box 800 (margin B) (scene B s) (scene B v) := by
  refine ⟨gap B,?_⟩
  intro z hz hn
  obtain ⟨h,hlo⟩ := region B s v hz hn
  rcases h with h|h
  · apply (band (2/5)).blocks h Complex.norm_I (band_box lo) (gap B) hlo (sight_budget B lo h)
    intro w hw he
    have hd : ‖w-axle (2/5)‖ ∈ Ioo (69/200:ℝ) (7/20) := hw
    have hu : twist.map (xy w) = xy (axle (2/5+‖w-axle (2/5)‖)) := by
      rw [lower_turn hd.2.le,he,band_c,up_axis]
    exact rail B s v hu (by
      rw [abs_of_nonpos (by linarith [hd.2] : 2/5 + ‖w-axle (2/5)‖ - 1 ≤ 0)]
      constructor <;> linarith [hd.1,hd.2])
  apply (band (8/5)).blocks h (v := -Complex.I) (by simp) (band_box up) (gap B) hlo (sight_budget B up h)
  intro w hw he
  have hd : ‖w-axle (8/5)‖ ∈ Ioo (69/200:ℝ) (7/20) := hw
  have hu : twist.map (xy w) = xy (axle (8/5-‖w-axle (8/5)‖)) := by
    rw [upper_turn hd.2.le,he,band_c,down_axis]
  exact rail B s v hu (by
    rw [abs_of_nonneg (by linarith [hd.2] : 0 ≤ 8/5 - ‖w-axle (8/5)‖ - 1)]
    constructor <;> linarith [hd.1,hd.2])


theorem box_convex : Convex ℝ box := by
  have hh : Convex ℝ strip := convex_Icc _ _
  have hc : Convex ℝ frame := square_eq ▸ hh.prod hh
  exact hc.linear_preimage xy.toLinearMap

theorem box_bound (z : ℂ) (hz : z ∈ box) : ‖z‖ ≤ 3 := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := xy_box.mp hz
  nlinarith [Hills.norm_formula z]

theorem scene_nonneg (z : ℂ) (hz : z ∈ box) : 0 ≤ scene B s z := by
  have ht := bent_ok B s twist
  by_cases hi : xy z ∈ Paired.Sard.inner
  · exact (ht.pos _ hi).le
  exact (ht.rim _ hz hi).ge

theorem common_images : SameImages box 800 (margin B) (scene B s) (scene B v) :=
  (shield B s v).images box_convex box_bound (scene_nonneg B s) (scene_nonneg B v)

end Water.Wrap
