import Grooves.PlainRecord
import Grooves.Mask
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
variable (A : Tilt) {x y u v a L : ℝ} {p q : Plane}

/-- On the active set the squared cap radius is one-Lipschitz in ground distance.
    These coordinate bounds are independent of the tilt. -/
theorem coordinates_small (h : r2 x y < 1/32) :
    |x| ≤ 1.1 ∧ axis x = x ∧ rho (probe (x,y)) ≤ 0.18 := by
  have hr : rho (probe (x,y)) ≤ 0.18 := by
    have ht : rho (probe (x,y))^2 < 1/32 := (rho2 (x,y)).trans_lt h
    nlinarith
  have hx : |x^2-1| ≤ 0.18 := (rho_x (probe (x,y))).trans hr
  have hx' := (abs_le.mp hx).2
  exact ⟨by nlinarith [sq_abs x],axis_id (by linarith),hr⟩

theorem probe_estimate (hx : r2 x y < 1/32) (hu : r2 u v < 1/32) :
    euclidean.step (probe (x,y)) (probe (u,v)) ≤ 2.7 * euclidean.step (x,y) (u,v) := by
  obtain ⟨hx',hx0,_⟩ := coordinates_small hx
  obtain ⟨hu',hu0,_⟩ := coordinates_small hu
  have he : (x+u)^2 ≤ 2.2^2 := by
    have hh : |x+u| ≤ 2.2 := by linarith [abs_add_le x u]
    nlinarith [sq_abs (x+u),abs_nonneg (x+u)]
  simp only [Ruler.step,euclidean,probe,offset,hx0,hu0,sub_sub_sub_cancel_right]
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (x-u)^2+(y-v)^2),sq_sub_sq]
  exact ⟨by positivity,by
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (x-u)),sq_nonneg (x-u),
      sq_nonneg (y-v),sq_nonneg ((x-u)+(y-v))]⟩

theorem radius_estimate (hp : r2 p.1 p.2 < 1/32) (hq : r2 q.1 q.2 < 1/32) :
    |r2 p.1 p.2-r2 q.1 q.2| ≤ euclidean.step p q := by
  have hr : rho (probe p)+rho (probe q) ≤ 0.36 :=
    add_le_add (coordinates_small hp).2.2 (coordinates_small hq).2.2 |>.trans (by norm_num)
  rw [← rho2 p,← rho2 q,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (rho_nonneg _) (rho_nonneg _))]
  have hv := (rho_lip (probe p) (probe q)).trans (probe_estimate hp hq)
  exact (mul_le_mul hr hv (abs_nonneg _) (by norm_num)).trans
    (by linarith [Linear.dist_nonneg p q])

def mask (p : Plane) := edge p.1 * edge p.2 * A.cut Linear.cover p
def phase (n : ℕ) (p : Plane) := (100*r2 p.1 p.2-1)*n*(2*π)
def wave (n : ℕ) (p : Plane) := (1-Real.cos (phase n p))/2

theorem split_cut (ha : a ∈ Icc (0:ℝ) 6) (n : ℕ) (p : Plane) :
    A.mapH (train n ha) p = back p - a*A.mask p*wave n p := by
  simp only [mapH,back,cut,train,waves,Linear.cover,mask,wave,phase]
  ring

theorem mask_height (p : Plane) : A.mask p = back p - A.mapH Linear.cover p := by
  simp only [mask,back,mapH]
  ring

theorem mask_bounds (p : Plane) : |A.mask p| ≤ 2 := by
  have h := A.cut_bounds Linear.cover p
  have h1 := (taper_bounds (r2 p.1 p.2)).2
  have h2 : A.cut Linear.cover p ≤ 2 := by
    change Linear.cover.b (r2 p.1 p.2) ≤ 1 at h1
    linarith [h.2]
  have h0 := mul_nonneg (Climb.Ring.edge_nn p.1) (Climb.Ring.edge_nn p.2)
  have h3 := mul_le_one₀ (edge_le p.1) (Climb.Ring.edge_nn _) (edge_le p.2)
  unfold mask
  rw [abs_of_nonneg (mul_nonneg h0 h.1)]
  exact (mul_le_mul_of_nonneg_left h2 h0).trans (mul_le_of_le_one_left (by norm_num) h3)

theorem active (hp : A.mask p ≠ 0) : r2 p.1 p.2 < 1/32 := by
  by_contra! h
  exact hp (by rw [mask, A.cut_off Linear.cover h, mul_zero])

theorem wave_bound (n : ℕ) (p : Plane) : |wave n p| ≤ 1 := by
  rw [wave,abs_le]
  constructor <;> linarith [Real.cos_le_one (phase n p),Real.neg_one_le_cos (phase n p)]

theorem wave_lip (n : ℕ) (hp : A.mask p ≠ 0) (hq : A.mask q ≠ 0) :
    |wave n p-wave n q| ≤ 100*π*n*euclidean.step p q := by
  have h := Linear.cos_lip (phase n q) (phase n p)
  have h1 : |phase n q-phase n p| ≤ 200*π*n*euclidean.step p q := by
    rw [show phase n q-phase n p = 200*π*n*(r2 q.1 q.2-r2 p.1 p.2) by unfold phase;ring,
      abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 200*π*n by positivity),abs_sub_comm (r2 q.1 q.2)]
    exact mul_le_mul_of_nonneg_left (radius_estimate (A.active hp) (A.active hq)) (by positivity)
  rw [wave,wave,← sub_div,sub_sub_sub_cancel_left,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem masked (n : ℕ) (p q : Plane) :
    |A.mask p*wave n p-A.mask q*wave n q| ≤ |A.mask p-A.mask q| + 200*π*n*euclidean.step p q := by
  have hz := mul_nonneg (show (0:ℝ) ≤ 200*π*n by positivity) (Linear.dist_nonneg p q)
  by_cases hp : A.mask p = 0
  · rw [hp,zero_mul,zero_sub,zero_sub,abs_neg,abs_neg,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (wave_bound n q)).trans
      (le_add_of_nonneg_right hz)
  by_cases hq : A.mask q = 0
  · rw [hq,zero_mul,sub_zero,sub_zero,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (wave_bound n p)).trans
      (le_add_of_nonneg_right hz)
  rw [show A.mask p*wave n p-A.mask q*wave n q =
    (A.mask p-A.mask q)*wave n p + A.mask q*(wave n p-wave n q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hv := mul_le_mul (A.mask_bounds q) (A.wave_lip n hp hq) (abs_nonneg _) (by norm_num)
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (wave_bound n p))
    (by linarith)

/-- The mask's slope can depend on the angle. Only the product with the depth matters. -/
theorem cap_train (hb : SlopeCap back L) {K : ℝ} (hk : SlopeCap (A.mapH Linear.cover) K)
    (ha : a ∈ Icc (0:ℝ) 6) (hs : a*(L+K) ≤ 1) (n : ℕ) :
    SlopeCap (A.mapH (train n ha)) (L+1+200*π*n*a) := by
  have hn := hb.1
  have ha' := ha.1
  refine ⟨by positivity,?_⟩
  intro p hp q hq
  have he := hb.2 p hp q hq
  have hu : |A.mask p-A.mask q| ≤ (L+K)*euclidean.step p q := by
    rw [A.mask_height,A.mask_height,sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    linarith [hk.2 p hp q hq]
  rw [A.split_cut ha,A.split_cut ha,sub_sub_sub_comm,mul_assoc,mul_assoc a (A.mask q),← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg ha']
  have h1 := mul_le_mul_of_nonneg_left (A.masked n p q) ha'
  have h2 := mul_le_mul_of_nonneg_left hu ha'
  linarith [mul_le_mul_of_nonneg_right hs (Linear.dist_nonneg p q)]

end Tilt

end Sharp
end Grooves
