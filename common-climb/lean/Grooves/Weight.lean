import Grooves.Switch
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

def weight (p : Plane) := s.T p*(s.S p.2-1+s.K p.2)

@[fun_prop] theorem weight_smooth : ContDiff ℝ ∞ s.weight := by
  unfold weight
  fun_prop

theorem dist_pos (p q : Plane) : 0 ≤ euclidean.step p q :=
  (abs_nonneg _).trans (euclidean.horiz _ _)

theorem signed_bound (y : ℝ) : |s.S y-1+s.K y| ≤ 2 := by
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (s.S_bound y)
  obtain ⟨c,d⟩ := s.K_bounds y
  constructor <;> linarith

theorem weight_bound (p : Plane) : |s.weight p| ≤ 2 := by
  rw [weight,abs_mul,abs_of_nonneg (s.T_bounds p).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (s.T_bounds p).2).trans (s.signed_bound _)

theorem weight_outer (x : ℝ) (hy : 2*s.a ≤ |y|) : |s.weight (x,y)| ≤ 1 := by
  change |s.T (x,y)*(s.S y-1+s.K y)| ≤ 1
  rw [s.K_high hy,sub_add_cancel,abs_mul,abs_of_nonneg (s.T_bounds _).1]
  exact mul_le_one₀ (s.T_bounds _).2 (abs_nonneg _) (s.S_bound _)

theorem weight_edge (hx : 1 ≤ |x|) (y : ℝ) : s.weight (x,y) = 0 := by
  have hz : s.T (x,y) = 0 := by
    by_contra h
    exact (s.active_x (show s.c*|x| ≤ s.V (x,y) by linarith [s.T_open h,s.hp])).not_ge hx
  rw [weight,hz,zero_mul]

theorem weight_diff (x y u v : ℝ) :
    |s.weight (x,y)-s.weight (u,v)| ≤
      2*|s.T (x,y)-s.T (u,v)|+|s.S y-s.S v|+|s.K y-s.K v| := by
  have h : s.weight (x,y)-s.weight (u,v) =
      (s.T (x,y)-s.T (u,v))*(s.S y-1+s.K y)+s.T (u,v)*((s.S y-s.S v)+(s.K y-s.K v)) := by
    simp only [weight];ring
  rw [h,add_assoc,mul_comm 2]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (s.T_bounds _).1]
  exact add_le_add (mul_le_mul_of_nonneg_left (s.signed_bound y) (abs_nonneg _))
    ((mul_le_of_le_one_left (abs_nonneg _) (s.T_bounds _).2).trans (abs_add_le _ _))

/-- A single finite bound suffices both in the plane and for comparisons
    along a column, measured there relative to the fall of phi. -/
def W := 12*s.L/s.η+4/s.a+2*s.L/s.w

theorem Wp : 0 < s.W := by
  have := s.lp;have := s.hp;have := s.ap;have := s.w_pos
  unfold W
  positivity

theorem weight_lip (x y u v : ℝ) :
    |s.weight (x,y)-s.weight (u,v)| ≤ s.W * euclidean.step (x,y) (u,v) := by
  let z := euclidean.step (x,y) (u,v)
  have hz : 0 ≤ z := dist_pos _ _
  have hx : |x-u| ≤ z := euclidean.horiz _ _
  have hy : |y-v| ≤ z := euclidean.vert _ _
  have ha : |s.V (x,y)-s.V (u,v)| + s.c*|x-u| ≤ 3*s.L*z := by
    have hb := (s.V_split x y u v).trans (add_le_add (s.H_lip x u) (s.phi_lip y v))
    have hc : 405+s.c ≤ 2*s.L := by linarith [s.cd,s.ds,s.large]
    have h1 : 0 ≤ s.c := by linarith [s.cp]
    linarith [mul_le_mul_of_nonneg_left hx h1,mul_le_mul_of_nonneg_right hc hz,
      mul_le_mul_of_nonneg_left hy s.lp.le,mul_nonneg s.lp.le hz]
  have ht := (s.T_lip x y u v).trans (mul_le_mul_of_nonneg_left ha
    (div_nonneg (by norm_num) s.hp.le))
  have hs := (s.S_lip y v).trans (mul_le_mul_of_nonneg_left hy
    (div_nonneg (by norm_num) s.ap.le))
  have hp : |s.phi y-s.phi v| ≤ s.L*z := by
    linarith [s.phi_lip y v,mul_le_mul_of_nonneg_left hy s.lp.le,
      abs_nonneg (s.phi y-s.phi v),mul_nonneg s.lp.le hz]
  have hk := (s.K_lip y v).trans (mul_le_mul_of_nonneg_left hp
    (div_nonneg (by norm_num) s.w_pos.le))
  apply (s.weight_diff x y u v).trans
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) hs) hk).trans
  unfold W z
  exact le_of_eq (by ring)

theorem weight_column (x : ℝ) (hy : s.S y = s.S v) :
    |s.weight (x,y)-s.weight (x,v)| ≤ s.W * |s.phi y-s.phi v| := by
  have he : |s.V (x,y)-s.V (x,v)| ≤ s.L*|s.phi y-s.phi v| := by
    change |s.H x*s.phi y-s.H x*s.phi v| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (s.H_bound x).1]
    exact mul_le_mul_of_nonneg_right (by linarith [s.H_ceil x,s.large]) (abs_nonneg _)
  have ht := s.T_lip x y x v
  rw [sub_self,abs_zero,mul_zero,add_zero] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left he (div_nonneg (by norm_num) s.hp.le))
  have hb := s.weight_diff x y x v
  rw [hy,sub_self,abs_zero,add_zero] at hb
  apply hb.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) (s.K_lip _ _)).trans
  have h : 4*s.L/s.η+2/s.w ≤ s.W := by
    unfold W
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    linarith [mul_nonneg s.lp.le (inv_nonneg.mpr s.hp.le),
      mul_nonneg (sub_nonneg.mpr (show 1 ≤ s.L by linarith [s.large]))
        (inv_nonneg.mpr s.w_pos.le),inv_nonneg.mpr s.ap.le]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  exact le_of_eq (by ring)

end Spec

end Sharp
end Grooves
