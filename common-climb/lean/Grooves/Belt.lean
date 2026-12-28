import Grooves.Weight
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

def tiny := min (s.η/8) (min (s.δ/2) (s.η/s.W))

theorem tiny_pos : 0 < s.tiny :=
  lt_min (by linarith [s.hp]) (lt_min (by linarith [s.accuracy]) (div_pos s.hp s.Wp))

def cuts : Cuts s.c s.d s.η s.tiny :=
  Classical.choice (cuts_exist (by linarith [s.cp]) s.cd s.hp s.tiny_pos)

def B := s.cuts.B
def belt (p : Plane) := s.V p+s.B p.1*s.weight p

@[fun_prop] theorem B_smooth : ContDiff ℝ ∞ s.B := s.cuts.smooth
@[fun_prop] theorem belt_smooth : ContDiff ℝ ∞ s.belt := by unfold belt;fun_prop

theorem B_bdd (x : ℝ) : 0 ≤ s.B x ∧ s.B x ≤ s.η/8 ∧ 2*s.B x ≤ s.δ ∧ s.B x*s.W ≤ s.η := by
  have h := s.cuts.bound x
  have h₁ : s.B x ≤ min (s.η/8) (min (s.δ/2) (s.η/s.W)) := h.2
  have h₂ := le_min_iff.mp (le_min_iff.mp h₁).2
  exact ⟨h.1,(le_min_iff.mp h₁).1,by linarith [h₂.1],(le_div_iff₀ s.Wp).mp h₂.2⟩

theorem B_zero : s.B 0 = 0 := s.cuts.quiet.self_of_nhds
theorem B_flip (x : ℝ) : s.B (-|x|) = s.B x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact s.cuts.symm _
  rw [abs_of_nonpos h,neg_neg]

theorem belt_exp (x y : ℝ) :
    s.belt (x,y) = s.V (x,y)+s.B x*s.T (x,y)*(s.S y-1+s.K y) := by
  change s.V (x,y)+s.B x*(s.T (x,y)*(s.S y-1+s.K y)) = _
  ring

theorem belt_even (x y : ℝ) : s.belt (-x,y) = s.belt (x,y) := by
  rw [s.belt_exp,s.belt_exp,s.V_even,s.T_even,show s.B (-x) = s.B x from s.cuts.symm _]

theorem belt_flip (x y : ℝ) :
    s.belt (x,-y) = s.V (x,y)+s.B x*s.T (x,y)*(-s.S y-1+s.K y) := by
  rw [s.belt_exp,s.V_flip,s.T_flip,s.S_odd,s.K_even]

theorem belt_deviation (x y : ℝ) : |s.belt (x,y) - s.V (x,y)| ≤ s.η/4 := by
  rw [belt,add_sub_cancel_left,abs_mul,abs_of_nonneg (s.B_bdd x).1]
  have h := s.B_bdd x
  exact (mul_le_mul_of_nonneg_left (s.weight_bound _) h.1).trans (by linarith [h.2.1])

theorem belt_sum (x y : ℝ) :
    (s.belt (x,y)+s.belt (x,-y))/2 ≤ s.V (x,y) := by
  rw [s.belt_flip,s.belt_exp]
  have h := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (s.B_bdd x).1 (s.T_bounds (x,y)).1) (sub_nonpos.mpr (s.K_bounds y).2)
  linarith

theorem belt_diff (x y : ℝ) :
    |s.belt (x,y)-s.belt (x,-y)| = 2*s.B x*s.T (x,y)*|s.S y| := by
  rw [s.belt_flip,s.belt_exp,show s.V (x,y)+s.B x*s.T (x,y)*(s.S y-1+s.K y)-
    (s.V (x,y)+s.B x*s.T (x,y)*(-s.S y-1+s.K y)) = 2*s.B x*s.T (x,y)*s.S y by ring,
    abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (s.B_bdd x).1) (s.T_bounds _).1)]

theorem belt_close (x y : ℝ) : |s.belt (x,y)-s.belt (x,-y)| ≤ s.δ := by
  rw [s.belt_diff]
  have h := s.B_bdd x
  have ha : 0 ≤ 2*s.B x := by linarith [h.1]
  exact (mul_le_of_le_one_right (mul_nonneg ha (s.T_bounds _).1) (s.S_bound _)).trans
    ((mul_le_of_le_one_right ha (s.T_bounds _).2).trans h.2.2.1)

theorem belt_plain (h : s.T (x,y) = 0) : s.belt (x,y) = s.V (x,y) := by
  rw [s.belt_exp,h];ring

theorem belt_axis (y : ℝ) : s.belt (0,y) = s.V (0,y) := by rw [s.belt_exp,s.B_zero];ring

theorem belt_height (x y : ℝ) : s.belt (x,y) ≤ 401 := by
  linarith [(abs_le.mp (s.belt_deviation x y)).2,(s.V_bound x y).2,s.hs,s.small]

theorem belt_live (h : s.T (x,y) ≠ 0) : s.c*|x|+3*s.η/4 < s.belt (x,y) := by
  linarith [s.T_open h,(abs_le.mp (s.belt_deviation x y)).1]

theorem belt_rim (h : 2 ≤ |x| ∨ 2 ≤ |y|) : s.belt (x,y) = 0 := by
  have he : s.T (x,y) = 0 := by
    by_contra hn
    linarith [s.T_open hn,s.V_edge h,s.hp,
      mul_nonneg (show 0 ≤ s.c by linarith [s.cp]) (abs_nonneg x)]
  rw [s.belt_plain he,s.V_edge h]

theorem belt_pos (hx : |x| < 2) (hy : |y| < 2) : 0 < s.belt (x,y) := by
  by_cases h : s.T (x,y) = 0
  · rw [s.belt_plain h]
    exact s.V_pos hx hy
  linarith [s.belt_live h,s.hp,mul_nonneg (show 0 ≤ s.c by linarith [s.cp]) (abs_nonneg x)]

theorem belt_flat (x : ℝ) (hy : |y| ≤ s.a) : s.belt (x,y) ≤ s.H x := by
  rw [s.belt_exp,s.V_in _ hy,s.K_low hy,add_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (s.B_bdd _).1 (s.T_bounds _).1) (sub_nonpos.mpr (abs_le.mp (s.S_bound _)).2))

theorem belt_exit (x : ℝ) : s.belt (x,s.a) = s.H x := by
  have h := (abs_of_pos s.ap).le
  rw [s.belt_exp,s.V_in _ h,s.K_low h,s.S_right le_rfl]
  ring

end Spec

end Sharp
end Grooves
