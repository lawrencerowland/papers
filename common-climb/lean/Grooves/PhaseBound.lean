import Grooves.Place
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Grid
variable {s : Spec} (G : Grid s) {i j : ℕ} {r t x y : ℝ} {p q u v : Plane}

theorem step_nn (p q : Plane) : 0 ≤ euclidean.step p q :=
  (abs_nonneg _).trans (euclidean.horiz _ _)

theorem edge_lip (i : ℕ) (hp : s.a ≤ rho p) (hq : s.a ≤ rho q) :
    |G.edgeR i (direction p).1-G.edgeR i (direction q).1| ≤ G.d*(G.K*euclidean.step p q) := by
  have hh := (G.control _ (G.finite_index i)).1 p q hp hq
  rw [edgeR,edgeR,add_sub_add_left_eq_sub,← mul_sub,add_sub_add_left_eq_sub,
    abs_mul,abs_of_pos G.dp]
  exact mul_le_mul_of_nonneg_left hh G.dp.le

theorem radius_lip (i : ℕ) (hp : s.a ≤ rho p) (hq : s.a ≤ rho q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |G.radius i (direction p).1 t-G.radius i (direction q).1 t| ≤
      G.d*(G.K*euclidean.step p q) := by
  have h₁ := abs_le.mp (G.edge_lip i hp hq)
  have h₂ := abs_le.mp (G.edge_lip (i+1) hp hq)
  have hw := sub_nonneg.mpr ht.2
  unfold radius
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁.1 hw,mul_le_mul_of_nonneg_left h₂.1 ht.1]
  linarith only [mul_le_mul_of_nonneg_left h₁.2 hw,mul_le_mul_of_nonneg_left h₂.2 ht.1]

theorem phase_estimate (hp : s.a ≤ rho p) (hq : s.a ≤ rho q)
    (ht : G.InCell i q) :
    G.d*G.width i (direction p).1*|G.phase i p-G.phase i q| ≤
      (1+G.d*G.K)*euclidean.step p q := by
  have he : rho p-rho q -
      (G.radius i (direction p).1 (G.phase i q)-G.radius i (direction q).1 (G.phase i q)) =
      G.d*G.width i (direction p).1*(G.phase i p-G.phase i q) := by
    rw [G.radius_restore,← G.edge_gap]
    have hh := G.radius_restore i p
    unfold radius at hh ⊢
    linarith only [hh]
  have h := abs_sub (rho p-rho q)
    (G.radius i (direction p).1 (G.phase i q)-G.radius i (direction q).1 (G.phase i q))
  rw [he,abs_mul,abs_of_pos (mul_pos G.dp (G.width_pos _ _))] at h
  linarith only [h,rho_lip p q,G.radius_lip i hp hq ht]

def cost (i : ℕ) (p : Plane) := 1-G.A.opening (G.index i) (direction p)

theorem cost_range (i : ℕ) (hp : 0 < rho p) : G.cost i p ∈ Icc (0:ℝ) 2 := by
  have h := abs_le.mp (G.A.opening_bounds (G.finite_index i) (dir_unit hp)).1
  unfold cost
  constructor <;> linarith

theorem cost_width (i : ℕ) (hp : 0 < rho p) :
    G.cost i p ≤ (1+G.A.e)*G.width i (direction p).1 := by
  have h := abs_le.mp (G.A.opening_bounds (G.finite_index i) (dir_unit hp)).2
  have hx := (G.A.extra_bounds (G.finite_index i) (direction p).1).1
  unfold cost width
  linarith only [h.1,mul_nonneg G.A.ep.le hx]

theorem cost_lip (i : ℕ) (hp : s.a ≤ rho p) (hq : s.a ≤ rho q) :
    |G.cost i p-G.cost i q| ≤ G.K*euclidean.step p q := by
  rw [cost,cost,sub_sub_sub_cancel_left,abs_sub_comm]
  exact (G.control _ (G.finite_index i)).2.2 p q hp hq

theorem cost_smooth (i : ℕ) (hp : 0 < rho p) : ContDiffAt ℝ ∞ (G.cost i) p :=
  contDiffAt_const.sub ((G.A.opening_smoothAt (G.finite_index i)
    (in_unitBox (dir_unit hp))).comp p (dir_smoothAt hp))

end Grid

end Sharp
end Grooves
