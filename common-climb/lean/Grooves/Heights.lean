import Grooves.Collar
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Summit
variable {s : Spec} (S : Summit s) {i j : ℕ} {r t x y : ℝ} {p q u v : Plane}

theorem height_cell (hi : i < S.G.n) (hc : S.G.InCell i p) :
    S.height p = S.base (S.G.mark i (S.G.phase i p)) -
      S.G.h*(bump S.G.A.e (S.G.phase i p)*S.G.cost i p) := by
  rw [S.height_in (S.G.cell_annulus hi hc).2,S.G.gauge_cell hi hc,S.G.depth_cell hi hc];rfl

theorem height_place (hi : i < S.G.n) (hu : rho u = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    S.height (S.G.place i u t) = S.base (S.G.mark i t) -
      S.G.h*(bump S.G.A.e t*(1-S.G.A.opening (S.G.index i) u)) := by
  rw [S.height_cell hi (S.G.place_in i hu ht),S.G.place_phase i hu ht.1,
    Grid.cost,S.G.place_dir i hu ht.1]

theorem top : S.height 0 = 800 := by
  rw [S.height_in (rho_origin.trans_le s.Rp.le),S.G.gauge_zero,
    S.G.depth_inner (rho_origin.trans_le s.ap.le),base]
  ring

theorem height_le (p : Plane) : S.height p ≤ 800 := by
  have hh : 0 ≤ S.outsideStep p := (rise_bounds S.ap _).1
  rw [height]
  exact (sub_le_self _ (mul_nonneg S.fall_pos.le hh)).trans
    ((sub_le_self _ (S.G.depth_nn p)).trans (S.base_le _))

theorem raised (hp : rho p ≤ s.R) : 790 ≤ S.height p := by
  rw [S.height_in hp]
  linarith [S.base_ge ⟨S.G.gauge_nn p,S.G.gauge_le p⟩,S.G.depth_le p,S.G.tiny,s.small]

theorem rim (h : rho p = s.R) : S.height p = S.base s.R := by
  rw [S.height_out h.ge,S.outsideStep_in h.le,mul_zero,sub_zero]

theorem tolerance (p : Plane) : |S.height p-S.height (reflect p)| ≤ s.δ := by
  rw [height,height,outsideStep,outsideStep,S.G.gauge_reflect,rho_reflect,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_left]
  exact S.G.depth_flip p

theorem mean (hp : rho p ≤ s.R) :
    (S.height p+S.height (reflect p))/2 =
    S.base (S.G.gauge p)-(S.G.depth p+S.G.depth (reflect p))/2 := by
  rw [S.height_in hp,S.height_in ((rho_reflect _).trans_le hp),S.G.gauge_reflect]
  ring

theorem high (hi : i ≤ S.G.n) (hz : S.G.z p = S.G.tick i) :
    (S.height p+S.height (reflect p))/2 = S.base (S.G.tick i) := by
  have hp := S.G.z_in (hz.trans_le ((S.G.tick_strict.monotone hi).trans_eq S.G.tick_last))
  rw [S.G.z_inner hp] at hz
  rw [S.mean hp,hz,S.G.depth_tick hz,S.G.depth_tick ((S.G.gauge_reflect p).trans hz)]
  ring

theorem low (hi : i < S.G.n) (hz : S.G.z p = S.G.mark i (1/2)) :
    (S.height p+S.height (reflect p))/2 = S.base (S.G.mark i (1/2))-S.G.h := by
  have hp := S.G.z_in (hz.trans_le ((S.G.mark_bounds i _).2.trans
    ((S.G.tick_strict.monotone (show i+1 ≤ S.G.n from hi)).trans_eq S.G.tick_last)))
  rw [S.G.z_inner hp] at hz
  rw [S.mean hp,hz,S.G.depth_mark hi hz]
  ring

end Summit

end Sharp
end Grooves
