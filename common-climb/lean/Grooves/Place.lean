import Grooves.Phase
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

def radius (i : ℕ) (x t : ℝ) :=
  G.edgeR i x + t*(G.edgeR (i+1) x-G.edgeR i x)
def place (i : ℕ) (u : Plane) (t : ℝ) := G.radius i u.1 t • u

theorem radius_zero (i : ℕ) (x : ℝ) : G.radius i x 0 = G.edgeR i x := by simp [radius]
theorem radius_one (i : ℕ) (x : ℝ) : G.radius i x 1 = G.edgeR (i+1) x := by simp [radius]

theorem radius_pos (i : ℕ) (x : ℝ) (ht : 0 ≤ t) : 0 < G.radius i x t :=
  add_pos_of_pos_of_nonneg (s.ap.trans_le (G.edge_min _ _)) (mul_nonneg ht (G.gap_pos _ _).le)

theorem place_rho (i : ℕ) (hu : rho u = 1) (ht : 0 ≤ t) :
    rho (G.place i u t) = G.radius i u.1 t := by
  rw [place,rho_scale _ (G.radius_pos i u.1 ht).le,hu,mul_one]

theorem place_dir (i : ℕ) (hu : rho u = 1) (ht : 0 ≤ t) :
    direction (G.place i u t) = u := dir_scaled hu (G.radius_pos _ _ ht)

theorem place_phase (i : ℕ) (hu : rho u = 1) (ht : 0 ≤ t) :
    G.phase i (G.place i u t) = t := by
  rw [phase,G.place_dir i hu ht,G.place_rho i hu ht,radius,add_sub_cancel_left,
    mul_div_cancel_right₀ _ (G.gap_pos i u.1).ne']

theorem place_in (i : ℕ) (hu : rho u = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    G.InCell i (G.place i u t) := by
  rw [InCell,G.place_phase i hu ht.1]
  exact ht

theorem radius_restore (i : ℕ) (p : Plane) :
    G.radius i (direction p).1 (G.phase i p) = rho p := by
  rw [radius,phase,div_mul_cancel₀ _ (G.gap_pos _ _).ne',add_sub_cancel]

theorem place_restore (i : ℕ) (hp : 0 < rho p) :
    G.place i (direction p) (G.phase i p) = p := by
  rw [place,G.radius_restore,dir_restore hp]

@[fun_prop] theorem place_smooth (i : ℕ) (u : Plane) : ContDiff ℝ ∞ (G.place i u) := by
  unfold place radius
  fun_prop

@[fun_prop] theorem place_cont (i : ℕ) (t : ℝ) : Continuous (fun u => G.place i u t) := by
  have h : ContDiff ℝ ∞ (fun u => G.place i u t) := by unfold place radius;fun_prop
  exact h.continuous

end Grid

end Sharp
end Grooves
