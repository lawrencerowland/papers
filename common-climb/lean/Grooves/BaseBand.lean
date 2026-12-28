import Grooves.Spine
import Grooves.Flanks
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

def V (p : Plane) := s.H p.1 * s.phi p.2

@[fun_prop] theorem V_smooth : ContDiff ℝ ∞ s.V := by unfold V;fun_prop

theorem V_even (x y : ℝ) : s.V (-x,y) = s.V (x,y) := by simp only [V,H_even]
theorem V_flip (x y : ℝ) : s.V (x,-y) = s.V (x,y) := by simp only [V,phi_even]

theorem V_in (x : ℝ) (hy : |y| ≤ s.a) : s.V (x,y) = s.H x := by
  simp only [V,s.phi_in hy,mul_one]

theorem V_pos (hx : |x| < 2) (hy : |y| < 2) : 0 < s.V (x,y) :=
  mul_pos (s.H_pos hx) (s.phi_pos hy)

theorem V_bound (x y : ℝ) : s.V (x,y) ∈ Icc (0:ℝ) (400+s.h) :=
  ⟨mul_nonneg (s.H_bound x).1 (s.phi_bounds y).1,
    (mul_le_of_le_one_right (s.H_bound x).1 (s.phi_bounds y).2).trans (s.H_bound x).2⟩

theorem V_edge (h : 2 ≤ |x| ∨ 2 ≤ |y|) : s.V (x,y) = 0 := by
  change s.H x*s.phi y = 0
  rcases h with h|h
  · rw [s.H_rim h,zero_mul]
  rw [s.phi_rim h,mul_zero]

theorem H_ceil (x : ℝ) : s.H x ≤ 400.01 := by linarith [(s.H_bound x).2,s.hs,s.small]

theorem phi_cost (x y : ℝ) : s.V (x,y) ≤ 400.01*s.phi y :=
  mul_le_mul_of_nonneg_right (s.H_ceil x) (s.phi_bounds y).1

theorem support_y (hv : s.η ≤ s.V (x,y)) : |y| ≤ (401-s.V (x,y))/(0.8*s.L) := by
  have h₁ : s.phi y ≤ 1-s.principal y+s.mix := by
    unfold phi
    have h₁ : s.principal y ≤ 1 := (rise_bounds (by norm_num : (0:ℝ) < 1/1000) _).2
    have h₂ : 0 ≤ s.tail y := (rise_bounds zero_lt_one _).1
    linarith [mul_nonneg s.mp.le h₂,mul_le_of_le_one_right s.mp.le h₁]
  have h₂ : |y| < 3*s.a+500/s.L := by
    by_contra! hn
    rw [s.principal_hi hn] at h₁
    linarith [s.phi_cost x y,show s.mix = s.η/100000 from rfl,s.hp]
  let z := (|y|-3*s.a)/(500/s.L)
  have hz : z ≤ 1 := (div_le_iff₀ s.wp).mpr (by linarith)
  have ha := rise_lip (by norm_num : (0:ℝ) < 1/1000) 1 z
  rw [rise_hi (by norm_num) le_rfl,abs_of_nonneg (sub_nonneg.mpr hz)] at ha
  have hb : 1-s.principal y ≤ 1.001*(1-z) := by
    change 1-rise (1/1000) z ≤ _
    linarith [(le_abs_self _).trans ha]
  have hc : 400*z = 0.8*s.L*|y|-2.4*(s.η/1000) := by
    rw [← s.aw]
    unfold z
    rw [div_div_eq_mul_div]
    ring
  rw [le_div_iff₀ (by linarith [s.large] : 0 < 0.8*s.L)]
  have hz0 : -0.001 ≤ z := by
    linarith [s.small,mul_nonneg s.lp.le (abs_nonneg y)]
  linarith [s.phi_cost x y,s.ms,s.small]

theorem V_core (hy : 1-s.R ≤ |y|) (x : ℝ) : s.V (x,y) < s.η := by
  by_contra! hn
  have h := (le_div_iff₀ (by linarith [s.large] : 0 < 0.8*s.L)).mp (s.support_y hn)
  linarith [mul_le_mul_of_nonneg_left hy s.lp.le,s.length_R,s.hp]

theorem V_split (x y u v : ℝ) : |s.V (x,y)-s.V (u,v)| ≤ |s.H x-s.H u|+401*|s.phi y-s.phi v| := by
  have e : s.V (x,y)-s.V (u,v) = (s.H x-s.H u)*s.phi y+s.H u*(s.phi y-s.phi v) := by
    simp only [V];ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (s.phi_bounds y).1,abs_of_nonneg (s.H_bound u).1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (s.phi_bounds y).2)
    (mul_le_mul_of_nonneg_right (by linarith [s.H_ceil u]) (abs_nonneg _))

theorem active_x (hv : s.c*|x| ≤ s.V (x,y)) : |x| < 1 := by
  by_contra! hn
  have he := le_mul_of_one_le_right (show 0 ≤ s.c by linarith [s.cp]) hn
  have h := (s.V_bound x y).2
  unfold c at he hv
  linarith [s.hs]

theorem clears (hv : s.c*|x|+s.η ≤ s.V (x,y)) (hu : |u| = 1) (hw : |v| = 1) :
    s.L*(1-√((x-u)^2+(y-v)^2)) < s.c*|x| := by
  have hd : s.c*|x| ≤ s.V (x,y) := by linarith [s.hp]
  have hc : 0 ≤ s.c := by linarith [s.cp]
  exact clearance s.large s.cp.le (s.active_x hd).le hd
    (s.support_y (by linarith [mul_nonneg hc (abs_nonneg x)] : s.η ≤ s.V (x,y))) hu hw

end Spec

end Sharp
end Grooves
