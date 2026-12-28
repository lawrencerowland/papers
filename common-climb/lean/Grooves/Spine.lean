import Grooves.Scale
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Spec
variable (s : Spec) {x y u v : ℝ}

/-- A nearly level spine increasing strictly from the pass to each spur. -/
def H (x : ℝ) := 400+s.h*evenRise 1 0 1 x-(400+s.h)*evenRise (1/100) 1 1 x

@[fun_prop] theorem H_smooth : ContDiff ℝ ∞ s.H := by
  have h₁ := evenRise_smooth (e:=1) (a:=0) (b:=1) (by norm_num) le_rfl (by norm_num)
  have h₂ := evenRise_smooth (e:=1/100) (a:=1) (b:=1)
    (by norm_num) (by norm_num) (by norm_num)
  unfold H
  fun_prop

theorem H_even (x : ℝ) : s.H (-x) = s.H x := by simp only [H,evenRise,abs_neg]

theorem H_in (h : |x| ≤ 1) : s.H x = 400+s.h*rise 1 |x| := by
  simp only [H,evenRise,sub_zero,div_one,rise_lo (by norm_num : (0:ℝ) < 1/100)
    (sub_nonpos.mpr h),mul_zero,sub_zero]

theorem H_out (h : 1 ≤ |x|) : s.H x = (400+s.h)*(1-rise (1/100) (|x|-1)) := by
  simp only [H,evenRise,sub_zero,div_one,rise_hi zero_lt_one h]
  ring

theorem H_rim (h : 2 ≤ |x|) : s.H x = 0 := by
  rw [s.H_out (by linarith : 1 ≤ |x|),rise_hi (by norm_num) (by linarith)]
  ring

theorem H_start : s.H 0 = 400 := by
  rw [s.H_in (by norm_num : |(0:ℝ)| ≤ 1),abs_zero,rise_lo zero_lt_one le_rfl]
  ring

theorem H_inner (h : |x| ≤ 1) : s.H x ∈ Icc (400:ℝ) (400+s.h) := by
  rw [s.H_in h]
  exact ⟨le_add_of_nonneg_right (mul_nonneg s.pos.le (rise_bounds zero_lt_one _).1),
    add_le_add_left (mul_le_of_le_one_right s.pos.le (rise_bounds zero_lt_one _).2) _⟩

theorem H_bound (x : ℝ) : s.H x ∈ Icc (0:ℝ) (400+s.h) := by
  rcases le_total |x| 1 with h|h
  · exact ⟨(by norm_num : (0:ℝ) ≤ 400).trans (s.H_inner h).1,(s.H_inner h).2⟩
  rw [s.H_out h]
  have hp : 0 ≤ 400+s.h := by linarith [s.pos]
  have hi := rise_bounds (by norm_num : (0:ℝ) < 1/100) (|x|-1)
  exact ⟨mul_nonneg hp (sub_nonneg.mpr hi.2),mul_le_of_le_one_right hp (by linarith [hi.1])⟩

theorem H_up (h : |x| < |y|) (hy : |y| ≤ 1) : s.H x < s.H y := by
  rw [s.H_in (h.le.trans hy),s.H_in hy]
  gcongr
  · exact s.pos
  exact rise_strict zero_lt_one le_rfl ⟨abs_nonneg _,h.le.trans hy⟩
    ⟨abs_nonneg _,hy⟩ h

theorem H_down (hx : 1 ≤ |x|) (h : |x| < |y|) (hy : |y| ≤ 2) : s.H y < s.H x := by
  rw [s.H_out hx,s.H_out (hx.trans h.le)]
  apply mul_lt_mul_of_pos_left _ (by linarith [s.pos])
  have hh := rise_strict (by norm_num : (0:ℝ) < 1/100) (by norm_num)
    (show |x|-1 ∈ Icc (0:ℝ) 1 by constructor <;> linarith)
    (show |y|-1 ∈ Icc (0:ℝ) 1 by constructor <;> linarith) (by linarith)
  linarith

theorem H_pos (h : |x| < 2) : 0 < s.H x := by
  rcases le_total |x| 1 with hx|hx
  · linarith [(s.H_inner hx).1]
  have ha : |(2:ℝ)| = 2 := abs_of_pos (by norm_num)
  rw [← s.H_rim ha.ge]
  exact s.H_down hx (h.trans_eq ha.symm) ha.le

theorem H_lip_in (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |s.H x-s.H y| ≤ 2*s.h*|x-y| := by
  rw [s.H_in hx,s.H_in hy,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos s.pos]
  apply (mul_le_mul_of_nonneg_left (rise_lip zero_lt_one _ _) s.pos.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y)
    (show 0 ≤ 2*s.h by linarith [s.pos]))
  exact le_of_eq (by ring)

theorem H_lip (x y : ℝ) : |s.H x-s.H y| ≤ 405*|x-y| := by
  have a := evenRise_lip (by norm_num : (0:ℝ) < 1/100) 1 zero_lt_one x y
  have b := evenRise_lip zero_lt_one 0 zero_lt_one x y
  rw [H,H,sub_sub_sub_comm,add_sub_add_left_eq_sub,← mul_sub,← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos s.pos,abs_of_pos (show 0 < 400+s.h by linarith [s.pos])]
  apply (add_le_add (mul_le_mul_of_nonneg_left b s.pos.le)
    (mul_le_mul_of_nonneg_left a (show 0 ≤ 400+s.h by linarith [s.pos]))).trans
  nlinarith [mul_nonneg (sub_nonneg.mpr (s.hs.trans s.small).le) (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem H_anti : AntitoneOn s.H band := by
  intro x hx y hy h
  rcases h.eq_or_lt with rfl|hl
  · exact le_rfl
  apply (s.H_up _ _).le
  · rw [abs_of_nonpos hx.2,abs_of_nonpos hy.2]
    linarith
  rw [abs_of_nonpos hx.2]
  linarith [hx.1]

theorem H_negabs (x : ℝ) : s.H (-|x|) = s.H x := by
  simp only [H,evenRise,abs_neg,abs_abs]

theorem H_deriv (h : x ∈ Ioo (0:ℝ) 1) : 0 < deriv s.H x := by
  have he : s.H =ᶠ[𝓝 x] fun z => 400+s.h*rise 1 z := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz
    rw [s.H_in (by rw [abs_of_pos hz.1];exact hz.2.le : |z| ≤ 1),abs_of_pos hz.1]
  rw [he.deriv_eq]
  have h₁ := ((rise_smooth 1).differentiable (by simp) x).hasDerivAt
  have h₂ := ((h₁.const_mul s.h).const_add 400).deriv
  rw [h₂]
  exact mul_pos s.pos (rise_pos zero_lt_one le_rfl h)

end Spec

end Sharp
end Grooves
