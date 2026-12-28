import Grooves.BeltShape
import Grooves.BeltSlope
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

def rounded (t : ℝ) := joinH (s.h/1000) t (-t)
def drain (y : ℝ) := s.h/4*(y+1)^2+
    420*(rise (1/100) (-y-1) + rise (1/100) (y-1/10))
def spur (p : Plane) := 400+5*s.h-500*s.rounded (p.1+1)-s.drain p.2

theorem ep : 0 < s.h/1000 := by linarith [s.pos]

@[fun_prop] theorem rounded_smooth : ContDiff ℝ ∞ s.rounded :=
  (joinH_smooth _).comp (f:=fun t => (t,-t)) (by fun_prop)
@[fun_prop] theorem drain_smooth : ContDiff ℝ ∞ s.drain := by unfold drain;fun_prop
@[fun_prop] theorem spur_smooth : ContDiff ℝ ∞ s.spur := by unfold spur;fun_prop

theorem rounded_bounds (x : ℝ) : s.rounded x ∈ Icc |x| (|x|+s.h/1000) := by
  rw [abs_eq_max_neg]
  exact joinH_bounds s.ep _ _

theorem rounded_lip (x y : ℝ) : |s.rounded x-s.rounded y| ≤ |x-y| := by
  apply joinH_lip s.ep le_rfl
  rw [neg_sub_neg,abs_sub_comm]

theorem rounded_abs (x : ℝ) : s.rounded |x| = s.rounded x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,rounded,rounded,neg_neg,joinH_comm]

theorem rounded_strict (hx : |x| < |y|) : s.rounded x < s.rounded y := by
  let e := s.h/1000
  have he : 0 < e := s.ep
  have h (z : ℝ) : s.rounded z = e*(primitive ((|z|+|z|)/e)+(1-primitive 1))/2 := by
    rw [← s.rounded_abs z,rounded,joinH]
    rw [primitive_zero (div_nonpos_of_nonpos_of_nonneg
      (show -|z|-|z| ≤ 0 by linarith [abs_nonneg z]) s.ep.le),sub_neg_eq_add]
    unfold e
    ring
  rw [h x,h y]
  have h₁ := primitive_strict
    (div_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg x)) he.le)
    (div_lt_div_of_pos_right (add_lt_add hx hx) he)
  linarith [mul_lt_mul_of_pos_left h₁ he]

theorem drain_nn (y : ℝ) : 0 ≤ s.drain y := by
  have hi : 0 < s.h := s.pos
  exact add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (add_nonneg
      (rise_bounds (by norm_num : (0:ℝ) < 1/100) _).1
      (rise_bounds (by norm_num : (0:ℝ) < 1/100) _).1))

theorem drain_edge (hy : 2 ≤ |y|) : 420 ≤ s.drain y := by
  have hn : 0 ≤ s.h/4*(y+1)^2 := mul_nonneg (by linarith [s.pos]) (sq_nonneg _)
  unfold drain
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at hy
    rw [rise_hi (by norm_num : (0:ℝ) < 1/100) (show 1 ≤ y-1/10 by linarith)]
    linarith [(rise_bounds (by norm_num : (0:ℝ) < 1/100) (-y-1)).1]
  rw [abs_of_nonpos h] at hy
  rw [rise_hi (by norm_num : (0:ℝ) < 1/100) (show 1 ≤ -y-1 by linarith)]
  linarith [(rise_bounds (by norm_num : (0:ℝ) < 1/100) (y-1/10)).1]

theorem drain_low (hy : y ∈ Icc (-1:ℝ) (1/10)) : s.drain y ≤ s.h := by
  obtain ⟨hu,hv⟩ := hy
  rw [drain,rise_lo (by norm_num) (show -y-1 ≤ 0 by linarith),
    rise_lo (by norm_num) (show y-1/10 ≤ 0 by linarith)]
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ y+1) (show y+1 ≤ 2 by linarith) 2
  linarith [mul_le_mul_of_nonneg_left hh s.pos.le]

theorem drain_up (hy : -1 ≤ y) (h : y < v) : s.drain y < s.drain v := by
  rw [drain,drain,rise_lo (by norm_num) (show -y-1 ≤ 0 by linarith),
    rise_lo (by norm_num) (show -v-1 ≤ 0 by linarith)]
  have hq : (y+1)^2 < (v+1)^2 := by nlinarith
  have hs := rise_mono (by norm_num : (0:ℝ) < 1/100)
    (show y-1/10 ≤ v-1/10 by linarith)
  linarith [mul_lt_mul_of_pos_left hq s.pos]

theorem drain_down (hv : v ≤ -1) (h : y < v) : s.drain v < s.drain y := by
  rw [drain,drain,rise_lo (by norm_num) (show v-1/10 ≤ 0 by linarith),
    rise_lo (by norm_num) (show y-1/10 ≤ 0 by linarith)]
  have hq : (v+1)^2 < (y+1)^2 := by nlinarith
  have hs := rise_mono (by norm_num : (0:ℝ) < 1/100) (show -v-1 ≤ -y-1 by linarith)
  linarith [mul_lt_mul_of_pos_left hq s.pos]

theorem drain_lip_ord (h₁ : -2 ≤ y) (h : y ≤ v) (h₂ : v ≤ 2) :
    |s.drain v - s.drain y| ≤ 430*|v-y| := by
  have hp : (0:ℝ) < 1/100 := by norm_num
  have hu := rise_lip hp (-y-1) (-v-1)
  have hv := rise_lip hp (v-1/10) (y-1/10)
  rw [sub_sub_sub_cancel_right,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr h)] at hu
  rw [sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr h)] at hv
  have hs := rise_mono hp (show -v-1 ≤ -y-1 by linarith)
  have ht := rise_mono hp (show y-1/10 ≤ v-1/10 by linarith)
  have ha : -(v-y)*6 ≤ (v+1)^2-(y+1)^2 := by nlinarith
  have hb : (v+1)^2-(y+1)^2 ≤ (v-y)*6 := by nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr h),drain,drain,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha s.pos.le,
    mul_le_mul_of_nonneg_left hb s.pos.le,mul_le_mul_of_nonneg_right (s.hs.trans s.small).le
      (sub_nonneg.mpr h),(abs_le.mp hu).2,(abs_le.mp hv).2]

end Spec

end Sharp
end Grooves
