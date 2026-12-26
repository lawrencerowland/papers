import Water.Rings

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

/-! Exact lower and upper heights for the shared spiral screens.
A single strictly positive viewing angle works throughout the family,
however many different pass heights are realized. -/

open Spiral
variable {S : Set ℝ} (B : Layout S) (s v : S) {x y : ℝ}

def limit := Slide.hilltop B.M (1/3)
def height := Slide.hilltop B.M (51/200)
def margin := height B - limit B

theorem gap : 0 < margin B := by
  apply sub_pos.mpr
  have hs := step_strict
    (a := 1-16/9*(1/3)^2) (b := 1-16/9*(51/200)^2)
    (by norm_num) (by norm_num) (by norm_num)
  exact add_lt_add_left (mul_lt_mul_of_pos_left hs (sub_pos.mpr B.hM)) _

theorem limit_ge : B.M ≤ limit B := le_add_of_nonneg_right
  (mul_nonneg (sub_nonneg.mpr B.hM.le) (smoothTransition.nonneg _))

theorem positive_height : 0 < height B := by
  have hp := B.hm.trans_le (B.bottom.2 B.top.1)
  have hg := gap B
  unfold margin at hg
  linarith [limit_ge B]


/-! At an eye height up to 800 m even a camera against the edge of
the square cannot see over the screen. We prove the small numerical
inequality using only rational bounds and exp x ≥ 1+x. -/

def odds (t : ℝ) := (1-t)⁻¹ - t⁻¹

theorem logistic (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    1 - smoothTransition t = 1 / (1 + Real.exp (odds t)) := by
  have hp := Real.exp_pos (-t⁻¹)
  have hq := Real.exp_pos (-(1-t)⁻¹)
  have he : Real.exp (odds t) = Real.exp (-t⁻¹)/Real.exp (-(1-t)⁻¹) := by
    rw [← Real.exp_sub,odds];congr 1;ring
  rw [he,smoothTransition,expNegInvGlue,if_neg ht.1.not_ge,
    expNegInvGlue,if_neg (sub_pos.mpr ht.2).not_ge]
  field_simp
  ring

theorem exp_gain {u v : ℝ} (hu : 0 ≤ u) (hv : u+37/10 ≤ v) :
    15*(1+Real.exp u) ≤ 1+Real.exp v := by
  have hl : 30 ≤ Real.exp (37/10) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 37/240+1)
      (Real.add_one_le_exp (37/240)) 24
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact le_trans (by norm_num) h
  have hh : 1 ≤ Real.exp u := (Real.one_le_exp_iff.mpr hu)
  have hx := Real.exp_le_exp.mpr hv
  rw [Real.exp_add] at hx
  nlinarith

theorem ratio :
    15*(1 - smoothTransition (1-16/9*(51/200)^2)) ≤
    1 - smoothTransition (1-16/9*(1/3)^2) := by
  rw [logistic _ (by norm_num),logistic _ (by norm_num),← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_one,one_mul]
  apply exp_gain <;> norm_num [odds]

theorem near_top : 15*(800-height B) ≤ 800-limit B := by
  have he := mul_le_mul_of_nonneg_left ratio (sub_nonneg.mpr B.hM.le)
  unfold height limit Slide.hilltop
  linarith

theorem below_top : limit B ≤ 800 := by
  calc
    limit B ≤ B.M+(800-B.M) :=
      add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr B.hM.le)
        (smoothTransition.le_one _))
    _ = 800 := by ring


theorem box_radius {y : ℂ} (hy : y ∉ box) : 2 < ‖y‖ := by
  by_contra! hn
  have ha := abs_le.mp ((Complex.abs_re_le_norm y).trans hn)
  have hb := abs_le.mp ((Complex.abs_im_le_norm y).trans hn)
  exact hy (xy_box.mpr ⟨ha,hb⟩)

theorem near_bound {h : ℝ} (hh : h ∈ rangeCentre) (w : ℂ)
    (hw : ‖w-axle h‖ ≤ 7/20) : ‖w‖ ≤ 39/20 := by
  have h1 : ‖axle h‖ = h := by
    have hh' : 0 < h := by linarith [hh.1]
    have he : axle h = (h:ℂ)*Complex.I := by apply Complex.ext <;> simp
    rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh']
  linarith [norm_sub_norm_le w (axle h),hh.2]

theorem sight_budget {h : ℝ} {z : ℂ} (hh : h ∈ rangeCentre)
    (hz : ‖z-axle h‖ < 69/200) (y : ℂ) (hy : y ∉ box) (t : ℝ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hw : ‖Spiral.along z y t - (band h).c‖ < (band h).q) :
    (1-t)*limit B+t*800 ≤ height B := by
  let w := Spiral.along z y t
  have hh' : ‖w-axle h‖ < 7/20 := hw
  have hlow : 1/20 ≤ ‖y-w‖ := by
    linarith [box_radius hy,norm_sub_norm_le y w,near_bound hh w hh'.le]
  have hhigh : ‖w-z‖ ≤ 7/10 := by
    have hl := norm_sub_le (w-axle h) (z-axle h)
    rw [sub_sub_sub_cancel_right] at hl
    linarith
  have he : y-w = ((1-t:ℝ):ℂ)*(y-z) := by
    unfold w Spiral.along;push_cast;ring
  have hd : ‖y-w‖ = (1-t)*‖y-z‖ := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht.2)]
  have heq : t*‖y-w‖ = (1-t)*‖w-z‖ := by
    rw [hd,show ‖w-z‖ = _ from along_dist z y ht.1.le]
    ring
  have hu : t ≤ 14/15 := by
    linarith [mul_le_mul_of_nonneg_left hlow ht.1.le,
      mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr ht.2.le)]
  linarith [near_top B,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (below_top B))]

end Water.Wrap
