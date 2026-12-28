import Grooves.Landscape
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Dome
variable {s : Spec} (D : Dome s) {x y u v i : ℝ} {p q : Plane}

theorem hi_cases (hi : |i| = 1) : i = 1 ∨ i = -1 := by
  rcases le_total 0 i with h|h
  · exact Or.inl ((abs_of_nonneg h).symm.trans hi)
  right
  rw [abs_of_nonpos h] at hi
  linarith

theorem T_orient (hi : |i| = 1) (x y : ℝ) : s.T (x,i*y) = s.T (x,y) := by
  rcases hi_cases hi with rfl|rfl
  · rw [one_mul]
  rw [neg_one_mul,s.T_flip]

theorem under_band (hi : |i| = 1) (ha : s.T (x,y) ≠ 0) :
    D.F (orient i (west (x,y))) < s.c*|x| := by
  have hv := s.T_open ha
  have he := s.clears hv.le (show |(-1:ℝ)| = 1 by norm_num) (by norm_num : |(-1:ℝ)| = 1)
  rw [sub_neg_eq_add,sub_neg_eq_add] at he
  rcases lt_or_ge (rho (orient i (west (x,y)))) 1 with h|h
  · have h₁ := D.cone h
    rw [oriented_rho hi] at h₁
    change s.L*(1-rho (west (x,y))) < _ at he
    linarith [s.hp]
  rw [D.outside _ h]
  linarith [s.hp,mul_nonneg (show 0 ≤ s.c by linarith [s.cp]) (abs_nonneg x)]

theorem side_band (hi : |i| = 1) (ha : s.T (x,y) ≠ 0) :
    D.side i (x,y) = s.belt (x,i*y) := by
  have hb := s.belt_live ((T_orient hi x y).trans_ne ha)
  have hx := s.active_x (show s.c*|x| ≤ s.V (x,y) by linarith [s.hp,s.T_open ha])
  change s.c*|x|+3*s.η/4 < s.belt (orient i (x,y)) at hb
  apply s.layer_ridge
  · linarith [D.under_band hi ha,s.gap_le,s.hp]
  linarith [s.spur_clear hx.le y,s.gap_le,s.hp]

theorem actual_band (ha : s.T (x,y) ≠ 0) : D.land (x,y) = s.belt (x,y) := by
  rcases le_total x 0 with h|h
  · rw [D.land_faces (x,y) h,D.side_band (by norm_num : |(1:ℝ)| = 1) ha,one_mul]
  have hb : s.T (-x,-y) ≠ 0 := (s.T_turn x y).trans_ne ha
  have he := D.turn_faces (-x,-y) (neg_nonpos.mpr h)
  rw [D.side_band (by norm_num : |(-1:ℝ)| = 1) hb,neg_one_mul,neg_neg,s.belt_even] at he
  exact (show D.land (x,y) = turn D.land (-x,-y) by
    rw [turn,Function.comp_apply,show -(-x,-y) = (x,y) by ext <;> simp]).trans he

theorem land_axis (y : ℝ) : D.land (0,y) = s.belt (0,y) := by
  rw [D.land_faces (0,y) le_rfl,D.side_axis (by norm_num : |(1:ℝ)| = 1),one_mul]

theorem band_pair (ha : s.T (x,y) ≠ 0) :
    D.land (x,y) = s.belt (x,y) ∧ turn D.land (x,y) = s.belt (x,-y) := by
  refine ⟨D.actual_band ha,?_⟩
  change D.land (-x,-y) = _
  rw [D.actual_band ((s.T_turn x y).trans_ne ha),s.belt_even]

theorem active_clear (ha : s.T (x,y) ≠ 0) : s.R < distW (x,y) := by
  have hv : s.η ≤ s.V (x,y) := by
    linarith [s.T_open ha,mul_nonneg (show 0 ≤ s.c by linarith [s.cp]) (abs_nonneg x)]
  by_contra! hn
  have hu : |y+1| ≤ s.R := (rho_y (west (x,y))).trans hn
  have hy : 1-s.R ≤ |y| := by linarith [le_abs_self (y+1),neg_le_abs y]
  exact (s.V_core hy x).not_ge hv

theorem off_pair (h : x ≤ 0) (ha : s.T (x,y) = 0) (hc : s.R ≤ distW (x,y)) :
    D.land (x,y) = turn D.land (x,y) := by
  have hh : D.F (west (x,y)) = D.F (reflect (west (x,y))) :=
    D.collar_eq hc (rho_reflect (west (x,y))).symm
  have hy : s.belt (x,y) = s.belt (x,-y) := by
    rw [s.belt_plain ha,s.belt_plain ((s.T_flip _ _).trans ha),s.V_flip]
  rw [D.land_faces (x,y) h,D.turn_faces (x,y) h,side_def,side_def,one_mul,one_mul,
    neg_one_mul,neg_one_mul,hy]
  change s.layer _ (D.F (west (x,y))) _ = s.layer _ (D.F (reflect (west (x,y)))) _
  rw [hh]

theorem left_of_core (h : distW (x,y) ≤ s.R) : x < 0 := by
  exact lt_of_not_ge fun hx => s.Rs.not_ge ((left_out hx y).trans h)

theorem core_pair (h : distW (x,y) ≤ s.R) :
    D.land (x,y) = D.F (west (x,y)) ∧ turn D.land (x,y) = D.F (reflect (west (x,y))) := by
  have hx := (left_of_core h).le
  rw [D.land_faces (x,y) hx,D.turn_faces (x,y) hx,
    D.side_core (by norm_num : |(1:ℝ)| = 1) h,D.side_core (by norm_num : |(-1:ℝ)| = 1) h]
  simp only [orient,reflect,one_mul,neg_one_mul,Prod.mk.eta,and_self]

theorem close_left (hx : x ≤ 0) (y : ℝ) :
    |D.land (x,y)-turn D.land (x,y)| ≤ s.δ := by
  rcases le_total (distW (x,y)) s.R with h|h
  · rw [(D.core_pair h).1,(D.core_pair h).2]
    exact D.tolerance _
  by_cases ha : s.T (x,y) = 0
  · rw [D.off_pair hx ha h,sub_self,abs_zero]
    exact s.accuracy.le
  rw [(D.band_pair ha).1,(D.band_pair ha).2]
  exact s.belt_close _ _

theorem close (p : Plane) : |D.land p-turn D.land p| ≤ s.δ := by
  rcases p with ⟨x,y⟩
  rcases le_total x 0 with h|h
  · exact D.close_left h y
  have ht := D.close_left (neg_nonpos.mpr h) (-y)
  rw [turn,Function.comp_apply,show -(-x,-y) = (x,y) by ext <;> simp,abs_sub_comm] at ht
  exact ht

end Dome

end Sharp
end Grooves
