import Grooves.TiltSurface
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem edge_tilt (x : ℝ) {z : ℝ} (hu : |z| ≤ 1.2) (ht : t ∈ Ioo (0:ℝ) 1) :
    edge x ≤ edge ((1-t)*x+t*z) := by
  have h {s a : ℝ} (ha : -1.2 ≤ a) :
      ramp (-2) (-1.6) s ≤ ramp (-2) (-1.6) ((1-t)*s+t*a) := by
    rcases le_total s a with h|h
    · exact ramp_mono (by norm_num) (by nlinarith [ht.1])
    rw [after (by norm_num) (show -1.6 ≤ (1-t)*s+t*a by nlinarith [ht.2])]
    exact ramp_le ..
  rw [abs_le] at hu
  unfold edge
  rw [show -((1-t)*x+t*z) = (1-t)*(-x)+t*(-z) by ring]
  exact mul_le_mul (h hu.1) (h (by linarith [hu.2])) (ramp_nn ..) (ramp_nn ..)

def back (p : Plane) := edge p.1 * edge p.2 * bare p.1 p.2

theorem ridge_form (x : ℝ) : back (x,axis x) = edge x * crown x := by
  simp [back,bare,offset,edge_one ((axis_bound x).trans (by norm_num : (1.2:ℝ) ≤ 1.6))]

theorem on_ridge (hi : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn back frame (x,y)) :
    y = axis x := by
  by_contra hn
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hy : y ∈ strip := Ioo_subset_Icc_self hi.2
  have hc : axis x ∈ strip := by
    obtain ⟨ha,hb⟩ := abs_le.mp (axis_bound x)
    exact ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => (x,(1-t)*y+t*axis x))
    (by fun_prop) (by simp) (fun _ h => on_frame hx (blend_mem hy hc h))
  have hq : ((1-t)*y+t*axis x-axis x)^2 < (y-axis x)^2 := by
    rw [show (1-t)*y+t*axis x-axis x = (1-t)*(y-axis x) by ring,mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by nlinarith [ht.1,ht.2])
  have hh : bare x y < bare x ((1-t)*y+t*axis x) := by unfold bare offset;linarith
  have he := mul_le_mul_of_nonneg_left (edge_tilt y (axis_bound x) ht) (edge_pos hi.1).le
  exact hb.not_gt ((mul_lt_mul_of_pos_left hh (mul_pos (edge_pos hi.1) (edge_pos hi.2))).trans_le
    (mul_le_mul_of_nonneg_right he (by linarith [bare_pos hx hy])))


theorem r2_small (h : r2 x y ≤ 1/16) :
    1/2 ≤ |x| ∧ |x| ≤ 1.6 ∧ |offset x y| ≤ 1/4 ∧ |y| ≤ 1.6 := by
  unfold r2 at h
  have h₁ : |x^2-1| ≤ 1/4 := by nlinarith [sq_abs (x^2-1),sq_nonneg (offset x y)]
  have h₂ : |offset x y| ≤ 1/4 := by nlinarith [sq_abs (offset x y),sq_nonneg (x^2-1)]
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  refine ⟨by nlinarith [sq_abs x,abs_nonneg x],by nlinarith [sq_abs x],h₂,?_⟩
  have hh := abs_le.mp h₂
  unfold offset at hh
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (axis_bound x)).1,(abs_le.mp (axis_bound x)).2]

theorem uncut (hx : |x| ≤ 1.6) (hy : |y| ≤ 1.6) :
    A.mapH B (x,y) = bare x y - A.cut B (x,y) := by
  simp only [mapH,edge_one hx,edge_one hy,one_mul]

theorem cap (h : r2 x y ≤ 1/16) :
    A.mapH B (x,y) = 800-r2 x y-A.cut B (x,y) := by
  obtain ⟨ha,hb,_,hc⟩ := r2_small h
  have h1 : centre x ^ 2 = 1 := by
    rcases le_abs.mp ha with ht|ht
    · rw [centre_right ht,one_pow]
    rw [centre_left (by linarith)]
    norm_num
  rw [A.uncut B hb hc,bare,crown,h1,r2]
  ring

theorem left : A.mapH B (-1,-1) = 800 := by
  have h : r2 (-1) (-1) = 0 := by norm_num [r2,offset,axis_id (x:=-1) (by norm_num)]
  rw [A.cap B (h.trans_le (by norm_num)),h,cut]
  simp only [h,B.low 0 (by norm_num),zero_mul,sub_zero]

theorem right : A.mapH B (1,1) = 800 := by
  have h : r2 1 1 = 0 := by norm_num [r2,offset,axis_id (x:=1) (by norm_num)]
  rw [A.cap B (h.trans_le (by norm_num)),h,cut]
  simp only [h,B.low 0 (by norm_num),zero_mul,sub_zero]

end Tilt

end Sharp
end Grooves
