import Grooves.Layer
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

def west (p : Plane) : Plane := (p.1+1,p.2+1)
def east (p : Plane) : Plane := (1-p.1,p.2-1)
def orient (i : ℝ) (p : Plane) : Plane := (p.1,i*p.2)
def distW (p : Plane) := rho (west p)

@[fun_prop] theorem west_smooth : ContDiff ℝ ∞ west := by unfold west;fun_prop
@[fun_prop] theorem east_smooth : ContDiff ℝ ∞ east := by unfold east;fun_prop
@[fun_prop] theorem orient_smooth (i : ℝ) : ContDiff ℝ ∞ (orient i) := by unfold orient;fun_prop
@[fun_prop] theorem distW_cont : Continuous distW := rho_cont.comp west_smooth.continuous

theorem west_comm (p : Plane) : east (-p) = reflect (west p) := by
  ext <;> simp [east,west,reflect] <;> ring

theorem west_dist (p q : Plane) : euclidean.step (west p) (west q) = euclidean.step p q := by
  simp only [west,Ruler.step,add_sub_add_right_eq_sub]

theorem east_dist (p q : Plane) : euclidean.step (east p) (east q) = euclidean.step p q := by
  simp only [east,Ruler.step,euclidean,sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
  rw [show q.1-p.1 = -(p.1-q.1) by ring,neg_sq]

theorem neg_dist (p q : Plane) : euclidean.step (-p) (-q) = euclidean.step p q := by
  simp only [Ruler.step,Prod.fst_neg,Prod.snd_neg,neg_sub_neg]
  exact euclidean.step_comm _ _

theorem neg_in {p : Plane} (hp : p ∈ frame) : -p ∈ frame := by
  rw [← square_eq] at hp ⊢
  rcases hp with ⟨⟨a,b⟩,⟨c,d⟩⟩
  change -p.1 ∈ Icc (-2:ℝ) 2 ∧ -p.2 ∈ Icc (-2:ℝ) 2
  constructor <;> constructor <;> linarith

theorem orient_abs (hi : |i| = 1) (t : ℝ) : |i*t| = |t| := by rw [abs_mul,hi,one_mul]
theorem orient_sq (hi : |i| = 1) : i*i = 1 := by nlinarith [sq_abs i]
theorem orient_inv (hi : |i| = 1) (p : Plane) : orient i (orient i p) = p := by
  simp only [orient,← mul_assoc,orient_sq hi,one_mul]

theorem oriented_rho (hi : |i| = 1) (p : Plane) : rho (orient i p) = rho p := by
  simp only [rho,orient,mul_pow,show i^2 = 1 by nlinarith [orient_sq hi],one_mul]

theorem left_out (h : 0 ≤ x) (y : ℝ) : 1 ≤ distW (x,y) :=
  (show 1 ≤ |x+1| by linarith [le_abs_self (x+1)]).trans (rho_x (west (x,y)))

theorem right_out (h : x ≤ 0) (y : ℝ) : 1 ≤ rho (east (x,y)) :=
  (show 1 ≤ |1-x| by linarith [le_abs_self (1-x)]).trans (rho_x (east (x,y)))

def addWest (p : Plane) := s.layer (s.belt p) (D.F (west p)) (s.spur p)
def land (p : Plane) := s.layer (D.addWest p) (D.F (east p)) (s.spur (-p))

/-- In coordinates based at P, sign +1 represents the actual left half
    and sign −1 represents a half turn of the right half. -/
def side (i : ℝ) (p : Plane) :=
  s.layer (s.belt (orient i p)) (D.F (orient i (west p))) (s.spur p)
def Faces (i : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ p : Plane, p.1 ≤ 0 → f p = D.side i p

@[fun_prop] theorem addWest_smooth : ContDiff ℝ ∞ D.addWest :=
  s.layer_smooth s.belt_smooth (D.smooth.comp west_smooth) s.spur_smooth

@[fun_prop] theorem land_smooth : ContDiff ℝ ∞ D.land :=
  s.layer_smooth D.addWest_smooth (D.smooth.comp east_smooth) (s.spur_smooth.comp contDiff_neg)

theorem land_slope : SlopeCap D.land s.L := by
  refine ⟨s.lp.le,fun p hp q hq => s.layer_lip
    (s.layer_lip (s.belt_lip _ _) ?_ (s.spur_cap.2 p hp q hq)) ?_ ?_⟩
  · simpa only [west_dist] using D.slope (west p) (west q)
  · simpa only [east_dist] using D.slope (east p) (east q)
  simpa only [neg_dist] using s.spur_cap.2 (-p) (neg_in hp) (-q) (neg_in hq)

theorem addWest_off (h : 0 ≤ x) (y : ℝ) : D.addWest (x,y) = s.belt (x,y) :=
  s.layer_low (s.belt_nn x y) (D.outside _ (left_out h y)).le
    (by linarith [s.spur_away h y])

theorem land_west (h : x ≤ 0) (y : ℝ) : D.land (x,y) = D.addWest (x,y) := by
  apply s.layer_low ((s.belt_nn x y).trans (s.layer_ge _ _ _)) (D.outside _ (right_out h y)).le
  change s.spur (-x,-y) ≤ -10
  linarith [s.spur_away (neg_nonneg.mpr h) (-y)]

theorem land_faces : D.Faces 1 D.land := by
  rintro ⟨x,y⟩ hx
  rw [D.land_west hx,addWest,side]
  simp only [orient,one_mul,Prod.mk.eta]

theorem turn_faces : D.Faces (-1) (turn D.land) := by
  rintro ⟨x,y⟩ hx
  change D.land (-x,-y) = _
  rw [land,D.addWest_off (neg_nonneg.mpr hx),s.belt_even,side]
  simp only [orient,west,east,neg_mul,one_mul,show -(-x,-y) = (x,y) by ext <;> simp]
  rw [sub_neg_eq_add,add_comm (1:ℝ),show -y-1 = -(y+1) by ring]

theorem land_ge (x y : ℝ) : s.belt (x,y) ≤ D.land (x,y) :=
  (s.layer_ge _ _ _).trans (s.layer_ge _ _ _)

theorem side_def (i x y : ℝ) :
    D.side i (x,y) = s.layer (s.belt (x,i*y)) (D.F (x+1,i*(y+1))) (s.spur (x,y)) := rfl

theorem side_high (i x y : ℝ) (hd : 402 ≤ D.F (x+1,i*(y+1))) :
    D.side i (x,y) = D.F (x+1,i*(y+1)) :=
  s.layer_peak_near (s.belt_height _ _) hd (s.spur_le _ _)

theorem side_core (hi : |i| = 1) (hp : distW p ≤ s.R) :
    D.side i p = D.F (orient i (west p)) := by
  rcases p with ⟨x,y⟩
  apply D.side_high
  have hh : rho (orient i (west (x,y))) ≤ s.R := by rwa [oriented_rho hi]
  exact le_trans (by norm_num) (D.raised _ hh)

theorem side_off (hi : |i| = 1) (hw : 1 ≤ distW (x,y)) (hj : s.spur (x,y) ≤ -10) :
    D.side i (x,y) = s.belt (x,i*y) := by
  have hh : 1 ≤ rho (orient i (west (x,y))) := by rwa [oriented_rho hi]
  exact s.layer_low (s.belt_nn _ _) (D.outside _ hh).le hj

theorem side_axis (hi : |i| = 1) (y : ℝ) :
    D.side i (0,y) = s.belt (0,i*y) :=
  D.side_off hi (left_out le_rfl y) (by linarith [s.spur_away (le_refl 0) y])

theorem side_le (i x y : ℝ) : D.side i (x,y) ≤ 800 := by
  by_cases h : 402 ≤ D.F (x+1,i*(y+1))
  · rw [D.side_high _ _ _ h]
    exact D.le _
  have hu := max_le (s.belt_height x (i*y) |>.trans (by norm_num : (401:ℝ) ≤ 402))
    (le_of_not_ge h)
  have hv := (joinH_bounds s.gp (s.belt (x,i*y)) (D.F (x+1,i*(y+1)))).2
  have hk := max_le (show joinH s.gap (s.belt (x,i*y)) (D.F (x+1,i*(y+1))) ≤ 403 by
    linarith [s.gap_le,s.small]) (show s.spur (x,y) ≤ 403 by linarith [s.spur_le x y])
  rw [side_def,Spec.layer]
  exact (joinH_bounds s.gp _ _).2.trans (by linarith [s.gap_le,s.small])

end Dome

end Sharp
end Grooves
