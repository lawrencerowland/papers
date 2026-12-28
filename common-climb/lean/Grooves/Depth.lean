import Grooves.SplitRadius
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

def depth (p : Plane) := ∑ i ∈ Finset.range G.n, G.dip i p

@[fun_prop] theorem depth_smooth : ContDiff ℝ ∞ G.depth := by unfold depth;fun_prop

theorem depth_nn (p : Plane) : 0 ≤ G.depth p :=
  Finset.sum_nonneg (fun i _ => (G.dip_range i p).1)

theorem depth_cell (hi : i < G.n) (hc : G.InCell i p) : G.depth p = G.dip i p := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
  intro j _ hj
  rcases lt_or_gt_of_ne hj with h|h
  · exact G.dip_off (Or.inr (G.earlier hc h))
  exact G.dip_off (Or.inl (G.later hc h))

theorem depth_inner (hp : rho p ≤ s.a) : G.depth p = 0 :=
  Finset.sum_eq_zero (fun i _ => G.dip_off (Or.inl (G.phase_inner i hp)))

theorem depth_outer (hp : s.R ≤ rho p) : G.depth p = 0 :=
  Finset.sum_eq_zero (fun _ hi => G.dip_off
    (Or.inr (G.phase_outer (Finset.mem_range.mp hi) hp)))

theorem depth_le (p : Plane) : G.depth p ≤ 2*G.h := by
  rcases le_total (rho p) s.a with h|h
  · rw [G.depth_inner h];linarith [G.hp]
  rcases le_total s.R (rho p) with hr|hr
  · rw [G.depth_outer hr];linarith [G.hp]
  obtain ⟨i,hi,hc⟩ := G.annulus_cell h hr
  rw [G.depth_cell hi hc]
  exact (G.dip_range _ _).2

theorem depth_flip (p : Plane) :
    |G.depth (reflect p)-G.depth p| ≤ s.δ := by
  rw [abs_le]
  constructor <;> linarith [G.depth_nn p,G.depth_nn (reflect p),G.depth_le p,
    G.depth_le (reflect p),G.acc]

theorem depth_diff (hp : s.a ≤ rho p) (hq : s.a ≤ rho q) :
    G.depth q-G.depth p ≤ G.rate*euclidean.step p q := by
  rcases le_total s.R (rho q) with hr|hr
  · rw [G.depth_outer hr]
    exact (sub_nonpos.mpr (G.depth_nn p)).trans (mul_nonneg G.rate_pos.le (step_nn _ _))
  obtain ⟨i,hi,hc⟩ := G.annulus_cell hq hr
  have h : G.dip i p ≤ G.depth p := Finset.single_le_sum (f:=fun j => G.dip j p)
    (fun _ _ => (G.dip_range _ _).1) (Finset.mem_range.mpr hi)
  rw [G.depth_cell hi hc]
  exact (sub_le_sub_left h _).trans (G.dip_diff hp hq hc)

theorem depth_lip (p q : Plane) : |G.depth p-G.depth q| ≤ G.rate*euclidean.step p q := by
  apply glue_radius (r:=s.a)
  · intro u v hu hv
    rw [G.depth_inner hu,G.depth_inner hv,sub_self,abs_zero]
    exact mul_nonneg G.rate_pos.le (step_nn _ _)
  intro u v hu hv
  have h := G.depth_diff hv hu
  rw [euclidean.step_comm] at h
  exact abs_le.mpr ⟨by linarith [G.depth_diff hu hv],h⟩

theorem depth_pair (hi : i < G.n) (hc : G.InCell i p) :
    G.depth p+G.depth (reflect p) = 2*G.h*bump G.A.e (G.phase i p) := by
  have hc' : G.InCell i (reflect p) := by rw [InCell,G.phase_reflect];exact hc
  rw [G.depth_cell hi hc,G.depth_cell hi hc',G.dip_mirror]

end Grid

end Sharp
end Grooves
