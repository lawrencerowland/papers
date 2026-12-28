import Grooves.Belt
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

theorem slope_rows (x y u v : ℝ) :
    405*|x-u|+0.81*s.L*|y-v|+s.η*euclidean.step (x,y) (u,v) ≤
    s.L*euclidean.step (x,y) (u,v) := by
  let z := euclidean.step (x,y) (u,v)
  have hz : 0 ≤ z := dist_pos _ _
  have h : 0.52*|x-u|+0.81*|y-v| ≤ 0.98*z := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 0.98)]
    change _ ≤ √((x-u)^2+(y-v)^2)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_iff₀ (by norm_num)]
    linarith [sq_nonneg (0.81*|x-u|-0.52*|y-v|),sq_abs (x-u),sq_abs (y-v),
      sq_nonneg (x-u),sq_nonneg (y-v)]
  have hx := mul_le_mul_of_nonneg_right
    (show 405 ≤ 0.52*s.L by linarith [s.large]) (abs_nonneg (x-u))
  have ha := mul_le_mul_of_nonneg_right
    (show s.η ≤ 0.02*s.L by linarith [s.large,s.small]) hz
  change _ + s.η*z ≤ s.L*z
  linarith [mul_le_mul_of_nonneg_left h s.lp.le]

theorem belt_est (x y u v : ℝ) :
    |s.belt (x,y)-s.belt (u,v)| ≤ |s.H x-s.H u|+401*|s.phi y-s.phi v|+
      |s.weight (x,y)| * (s.d*|x-u|)+s.η*euclidean.step (x,y) (u,v) := by
  have e : s.belt (x,y)-s.belt (u,v) =
      s.V (x,y)-s.V (u,v)+s.weight (x,y)*(s.B x-s.B u)+
      s.B u*(s.weight (x,y)-s.weight (u,v)) := by simp only [belt];ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (s.B_bdd u).1]
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (s.V_split x y u v)
      (mul_le_mul_of_nonneg_left (s.cuts.lip x u) (abs_nonneg _))
  apply (mul_le_mul_of_nonneg_left (s.weight_lip _ _ _ _) (s.B_bdd _).1).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.B_bdd _).2.2.2 (dist_pos _ _)

theorem belt_out_slope (hx : 1 ≤ |x|) (y u v : ℝ) :
    |s.belt (x,y)-s.belt (u,v)| ≤ s.L*euclidean.step (x,y) (u,v) := by
  apply (s.belt_est x y u v).trans
  rw [s.weight_edge hx,abs_zero,zero_mul,add_zero]
  apply le_trans _ (s.slope_rows x y u v)
  exact add_le_add (add_le_add (s.H_lip x u) (s.phi_lip y v)) le_rfl

theorem belt_wide_slope (hx : |x| ≤ 1) (hy : 2*s.a ≤ |y|) (hu : |u| ≤ 1) (v : ℝ) :
    |s.belt (x,y)-s.belt (u,v)| ≤ s.L*euclidean.step (x,y) (u,v) := by
  apply (s.belt_est x y u v).trans
  apply le_trans _ (s.slope_rows x y u v)
  have hd : 0 ≤ s.d := by linarith [s.cp,s.cd]
  have hm := mul_le_of_le_one_left (mul_nonneg hd (abs_nonneg (x-u))) (s.weight_outer x hy)
  linarith [s.H_lip_in hx hu,s.phi_lip y v,mul_le_mul_of_nonneg_right
    (show 2*s.h+s.d ≤ 405 by linarith [s.hs,s.small,s.ds]) (abs_nonneg (x-u))]

theorem belt_narrow_slope (hx : |x| ≤ 1) (hy : |y| ≤ 2*s.a) (hu : |u| ≤ 1) (hv : |v| ≤ 2*s.a) :
    |s.belt (x,y)-s.belt (u,v)| ≤ s.L*euclidean.step (x,y) (u,v) := by
  apply (s.belt_est x y u v).trans
  have hd : 0 ≤ s.d := by linarith [s.cp,s.cd]
  have hm := mul_le_mul_of_nonneg_right (s.weight_bound (x,y)) (mul_nonneg hd (abs_nonneg (x-u)))
  have hφ := s.phi_fine (show |y| ≤ 3*s.a by linarith [s.ap])
    (show |v| ≤ 3*s.a by linarith [s.ap])
  have hx' : |x-u| ≤ euclidean.step (x,y) (u,v) := euclidean.horiz _ _
  have hy' : |y-v| ≤ euclidean.step (x,y) (u,v) := euclidean.vert _ _
  have hh := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*s.h+2*s.d by linarith [s.pos])
  have hk := mul_le_mul_of_nonneg_right (show 2*s.h+2*s.d+2*s.η ≤ s.L by linarith [s.room_x,s.pos])
    (dist_pos (x,y) (u,v))
  linarith [s.H_lip_in hx hu,mul_le_mul_of_nonneg_left hy' s.hp.le]

theorem belt_lip (p q : Plane) : |s.belt p-s.belt q| ≤ s.L*euclidean.step p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  rcases le_total |x| 1 with hx|hx
  · rcases le_total |u| 1 with hu|hu
    · rcases le_total |y| (2*s.a) with hy|hy
      · rcases le_total |v| (2*s.a) with hv|hv
        · exact s.belt_narrow_slope hx hy hu hv
        rw [abs_sub_comm,euclidean.step_comm]
        exact s.belt_wide_slope hu hv hx y
      exact s.belt_wide_slope hx hy hu v
    rw [abs_sub_comm,euclidean.step_comm]
    exact s.belt_out_slope hu v x y
  exact s.belt_out_slope hx y u v

end Spec

end Sharp
end Grooves
