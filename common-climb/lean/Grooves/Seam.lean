import Grooves.SummitPeak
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

def angle (x : ℝ) : Plane := (Real.cos x,Real.sin x)
theorem angle_unit (x : ℝ) : rho (angle x) = 1 := by
  rw [angle,rho];simp only [Real.cos_sq_add_sin_sq,Real.sqrt_one]

@[fun_prop] theorem angle_smooth : ContDiff ℝ ∞ angle := by unfold angle;fun_prop

theorem has_angle (hu : rho u = 1) : ∃ x, angle x = u := by
  obtain ⟨hl,hr⟩ := abs_le.mp ((rho_x u).trans_eq hu)
  have he := rho_sq u
  rw [hu] at he
  have h : 1-u.1^2 = u.2^2 := by linarith
  rcases le_total 0 u.2 with h₂|h₂
  · exact ⟨Real.arccos u.1,by rw [angle,Real.cos_arccos hl hr,Real.sin_arccos,h,Real.sqrt_sq h₂]⟩
  exact ⟨-Real.arccos u.1,by rw [angle,Real.cos_neg,Real.sin_neg,Real.cos_arccos hl hr,
    Real.sin_arccos,h,Real.sqrt_sq_eq_abs,abs_of_nonpos h₂,neg_neg]⟩

def seam (i : ℕ) (u : Plane) : Plane := S.G.edgeR i u.1 • u

@[fun_prop] theorem seam_smooth (i : ℕ) : ContDiff ℝ ∞ (S.seam i) := by
  unfold seam
  fun_prop

theorem seam_rho (i : ℕ) (hu : rho u = 1) : rho (S.seam i u) = S.G.edgeR i u.1 := by
  rw [seam,rho_scale _ (s.ap.le.trans (S.G.edge_min i u.1)),hu,mul_one]

theorem seam_in (hi : i ≤ S.G.n) (hu : rho u = 1) : rho (S.seam i u) ≤ s.R :=
  (S.seam_rho i hu).trans_le (((S.G.edge_incr _).monotone hi).trans_eq (S.G.edge_end _))

theorem place_zero (i : ℕ) (u : Plane) : S.G.place i u 0 = S.seam i u := by
  rw [Grid.place,S.G.radius_zero];rfl

theorem place_one (i : ℕ) (u : Plane) : S.G.place i u 1 = S.seam (i+1) u := by
  rw [Grid.place,S.G.radius_one];rfl

theorem seam_height (hi : i ≤ S.G.n) (hu : rho u = 1) :
    S.height (S.seam i u) = S.base (S.G.tick i) := by
  rcases lt_or_eq_of_le hi with h|h
  · rw [← S.place_zero,S.height_place h hu (left_mem_Icc.mpr zero_le_one),
      S.G.mark_zero,bump_zero S.G.A.ep (Or.inl le_rfl),zero_mul,mul_zero,sub_zero]
  rw [h,S.G.tick_last]
  exact S.rim ((S.seam_rho _ hu).trans (S.G.edge_end _))

theorem seam_arc (hi : i ≤ S.G.n) (hu : rho u = 1) (hv : rho v = 1) :
    InsideArc S.height s.R (S.seam i u) (S.seam i v) := by
  obtain ⟨x,rfl⟩ := has_angle hu
  obtain ⟨y,rfl⟩ := has_angle hv
  refine ⟨fun t => S.seam i (angle ((1-t)*x+t*y)),by fun_prop,
    by simp,by simp,fun t _ => S.seam_in hi (angle_unit _),?_⟩
  intro a _ b _ _
  simp only [Function.comp_apply,S.seam_height hi (angle_unit _),le_refl]

end Summit

end Sharp
end Grooves
