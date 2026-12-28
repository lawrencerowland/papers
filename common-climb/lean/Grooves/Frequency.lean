import Grooves.Price

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Linear

/-- A fixed angular mask. All frequency dependence is in one cosine. -/
def cover : Pulse where
  b := taper
  smooth := by
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    unfold taper
    fun_prop
  bounds z := ⟨(taper_bounds z).1,(taper_bounds z).2.trans (by norm_num)⟩
  low z hz := by
    rw [taper,smoothTransition.zero_of_nonpos (show 200*z-1 ≤ 0 by linarith),zero_mul]
  high z hz := by
    rw [taper,smoothTransition.zero_of_nonpos (show 100*(1/32-z) ≤ 0 by linarith),mul_zero]

def bare : Pulse := train 0 (a:=0) (by norm_num)
def z (p : Plane) := rad p.1 p.2
def A (p : Plane) := edge p.1 * edge p.2 * loss cover p.1 p.2
def phase (n : ℕ) (p : Plane) := (100*z p-1)*n*(2*π)
def wave (n : ℕ) (p : Plane) := (1-Real.cos (phase n p))/2

theorem split_hill {a : ℝ} (ha : a ∈ Icc (0:ℝ) 6) (n : ℕ) (p : Plane) :
    hill (train n ha) p = hill bare p - a*A p*wave n p := by
  simp only [hill,groundModel,loss,train,bare,waves,cover,A,wave,phase,z]
  ring

theorem mask_from_cover (p : Plane) : A p = hill bare p - hill cover p := by
  simp only [hill,groundModel,loss,train,bare,waves,cover,A]
  ring

theorem mask_bounds (p : Plane) : |A p| ≤ 2 := by
  have h := loss_bounds cover p.1 p.2
  have h1 := (taper_bounds (z p)).2
  have h2 : loss cover p.1 p.2 ≤ 2 := by
    change cover.b (rad p.1 p.2) ≤ 1 at h1
    linarith [h.2]
  have h0 := mul_nonneg (Climb.Ring.edge_nn p.1) (Climb.Ring.edge_nn p.2)
  have h3 := mul_le_one₀ (edge_le p.1) (Climb.Ring.edge_nn _) (edge_le p.2)
  unfold A
  rw [abs_of_nonneg (mul_nonneg h0 h.1)]
  exact (mul_le_mul_of_nonneg_left h2 h0).trans (mul_le_of_le_one_left (by norm_num) h3)

theorem small_radius {p : Plane} (hp : A p ≠ 0) : z p < 1/32 := by
  by_contra! h
  exact hp (by rw [A,loss_zero cover h,mul_zero])

variable {p q : Plane} {x y u v : ℝ}

theorem local_bounds (h : rad x y < 1/32) :
    |x^2-1| ≤ 1/5 ∧ |off x y| ≤ 1/5 ∧ |x| ≤ 11/10 ∧ 1/2 ≤ |x| := by
  have h1 : |x^2-1| ≤ 1/5 := by
    nlinarith [show (x^2-1)^2 < 1/32 from rad_u.trans_lt h,sq_abs (x^2-1)]
  have h2 : |off x y| ≤ 1/5 := by
    nlinarith [show (off x y)^2 < 1/32 from rad_v.trans_lt h,sq_abs (off x y)]
  exact ⟨h1,h2,by nlinarith [sq_abs x,(abs_le.mp h1).2],
    (close_to_centre (by linarith : rad x y ≤ 1/16)).1⟩

theorem squares (h : |x| ≤ 1/5) (h' : |y| ≤ 1/5) :
    |x^2-y^2| ≤ 2/5*|x-y| := by
  rw [sq_sub_sq,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [abs_add_le x y]

theorem norm_bound (x y : ℝ) :
    0.88*|x| + 0.4*|y| ≤ euclidean.norm x y := by
  change _ ≤ √(x^2+y^2)
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (0.4*|x|-0.88*|y|),sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]

theorem near (hp : A p ≠ 0) (hq : A q ≠ 0) :
    |z p-z q| ≤ euclidean.step p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  have hx : rad x y < 1/32 := small_radius hp
  have hu : rad u v < 1/32 := small_radius hq
  obtain ⟨h1,h2,h3,h4⟩ := local_bounds hx
  obtain ⟨k1,k2,k3,k4⟩ := local_bounds hu
  by_cases h : centre x = centre u
  · have ha := squares h1 k1
    have hb := squares h2 k2
    have he : |x^2-u^2| ≤ 2.2 * |x-u| := by
      rw [sq_sub_sq,abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le x u]) (abs_nonneg _)
    rw [sub_sub_sub_cancel_right] at ha
    rw [show off x y-off u v = y-v by rw [off,off,h,sub_sub_sub_cancel_right]] at hb
    change |rad x y-rad u v| ≤ euclidean.norm (x-u) (y-v)
    rw [rad,rad,add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith [norm_bound (x-u) (y-v)])
  have hxu : 1 ≤ |x-u| := by
    rcases le_abs.mp h4 with a|a <;> rcases le_abs.mp k4 with b|b
    · exact (h ((centre_right a).trans (centre_right b).symm)).elim
    · linarith [le_abs_self (x-u)]
    · linarith [neg_le_abs (x-u)]
    exact (h ((centre_left (by linarith : x ≤ -1/2)).trans
      (centre_left (by linarith : u ≤ -1/2)).symm)).elim
  exact (show |rad x y-rad u v| ≤ |x-u| by
    rw [abs_le];constructor <;> linarith [rad_nn x y,rad_nn u v]).trans (euclidean.horiz _ _)

end Linear
end Grooves
