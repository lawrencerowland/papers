import Grooves.Spur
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

theorem drain_lip (hy : y ∈ strip) (hv : v ∈ strip) :
    |s.drain y-s.drain v| ≤ 430*|y-v| := by
  rcases le_total y v with h|h
  · rw [abs_sub_comm,abs_sub_comm y v]
    exact s.drain_lip_ord hy.1 h hv.2
  exact s.drain_lip_ord hv.1 h hy.2

theorem spur_cap : SlopeCap s.spur s.L := by
  refine ⟨s.lp.le,?_⟩
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq
  rw [← square_eq] at hp hq
  have h := s.rounded_lip (x+1) (u+1)
  rw [add_sub_add_right_eq_sub] at h
  have ht : s.spur (x,y)-s.spur (u,v) =
      500*(s.rounded (u+1)-s.rounded (x+1))+(s.drain v-s.drain y) := by
    simp only [spur];ring
  have hn : 500*|x-u|+430*|y-v| ≤ 800*euclidean.step (x,y) (u,v) := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 800)]
    change _ ≤ √((x-u)^2+(y-v)^2)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_iff₀ (by norm_num)]
    linarith [sq_nonneg (430*|x-u|-500*|y-v|),sq_abs (x-u),sq_abs (y-v),
      sq_nonneg (x-u),sq_nonneg (y-v)]
  rw [ht]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<500),
    abs_sub_comm (s.rounded (u+1)),abs_sub_comm (s.drain v)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) (s.drain_lip hp.2 hq.2)).trans
    (hn.trans (mul_le_mul_of_nonneg_right s.large.le (dist_pos _ _)))

theorem spur_ceiling (x y : ℝ) :
    s.spur (x,y) ≤ 400+5*s.h-500*|x+1| := by
  change 400+5*s.h-500*s.rounded (x+1)-s.drain y ≤ _
  linarith [s.drain_nn y,(s.rounded_bounds (x+1)).1]

theorem spur_le (x y : ℝ) : s.spur (x,y) ≤ 401 := by
  linarith [s.spur_ceiling x y,abs_nonneg (x+1),s.hs,s.small]

theorem spur_low (hx : 1 ≤ |x+1|) (y : ℝ) : s.spur (x,y) ≤ -20 := by
  linarith [s.spur_ceiling x y,s.hs,s.small]

theorem spur_away (hx : 0 ≤ x) (y : ℝ) : s.spur (x,y) ≤ -20 :=
  s.spur_low (by linarith [le_abs_self (x+1)]) y

theorem spur_edge (h : 2 ≤ |x| ∨ 2 ≤ |y|) : s.spur (x,y) ≤ -10 := by
  rcases h with hx|hy
  · have ha : |x| ≤ |x+1|+1 := by
      simpa using abs_sub (x+1) (1:ℝ)
    linarith [s.spur_low (by linarith : 1 ≤ |x+1|) y]
  change 400+5*s.h-500*s.rounded (x+1)-s.drain y ≤ _
  linarith [s.drain_edge hy,(s.rounded_bounds (x+1)).1,abs_nonneg (x+1),s.hs,s.small]

theorem spur_clear (hx : |x| ≤ 1) (y : ℝ) : s.spur (x,y) < s.c*|x| := by
  have ha : 1-|x| ≤ |x+1| := by
    linarith [le_abs_self (x+1),neg_le_abs x]
  have hc : 400+5*s.h < s.c := by unfold c h;linarith [s.hp]
  linarith [s.spur_ceiling x y,
    mul_nonneg (sub_nonneg.mpr (show s.c ≤ 500 by linarith [s.cd,s.ds])) (sub_nonneg.mpr hx)]

theorem spur_high (hy : y ∈ Icc (-1:ℝ) (1/10)) : 400+3*s.h < s.spur (-1,y) := by
  have h₀ := (s.rounded_bounds 0).2
  rw [abs_zero] at h₀
  change 400+3*s.h < 400+5*s.h-500*s.rounded (-1+1)-s.drain y
  rw [neg_add_cancel]
  linarith [s.drain_low hy,s.pos]

theorem spur_across (h : |x+1| < |u+1|) (y : ℝ) : s.spur (u,y) < s.spur (x,y) := by
  simp only [spur]
  linarith [s.rounded_strict h]

theorem spur_up (x : ℝ) (hy : -1 ≤ y) (h : y < v) : s.spur (x,v) < s.spur (x,y) := by
  simp only [spur]
  linarith [s.drain_up hy h]

theorem spur_down (x : ℝ) (hy : y ≤ -1) (h : v < y) : s.spur (x,v) < s.spur (x,y) := by
  simp only [spur]
  linarith [s.drain_down hy h]

end Spec

end Sharp
end Grooves
