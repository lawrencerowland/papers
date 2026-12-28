import Grooves.Radial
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

theorem starts_lower (hpq : rho p < rho q) (hq : rho q ≤ s.a) :
    S.height q < S.height p := by
  have hp := hpq.le.trans hq
  rw [S.height_in (hq.trans s.aR.le),S.height_in (hp.trans s.aR.le),
    S.G.depth_inner hp,S.G.depth_inner hq,sub_zero,sub_zero]
  apply S.base_anti (S.G.gauge_nn p)
  rw [S.G.gauge_inner hp,S.G.gauge_inner hq]
  have ha := pow_pos s.ap 2
  have hh (v : Plane) (h : rho v ≤ s.a) : rho v^2/s.a^2 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sq_nonneg _) ha.le,(div_le_iff₀ ha).mpr
      (by rw [one_mul];exact pow_le_pow_left₀ (rho_nonneg _) h _)⟩
  exact mul_lt_mul_of_pos_left (rise_strict zero_lt_one le_rfl (hh p hp) (hh q hq)
    (div_lt_div_of_pos_right (by nlinarith [rho_nonneg p]) ha)) S.G.pitch_pos

theorem start_peak (hp : rho p ≤ s.a) (hm : IsLocalMax S.height p) : p = 0 := by
  apply rho_zero
  apply le_antisymm _ (rho_nonneg p)
  by_contra! h
  have hc : Continuous (fun t : ℝ => t • p) := by fun_prop
  have hh : ∀ᶠ t in 𝓝 (1:ℝ), S.height (t • p) ≤ S.height p := by
    have hct := hc.continuousAt (x:=1) |>.tendsto
    simp only [one_smul] at hct
    exact hct.eventually hm
  obtain ⟨t,ht,ht',hb⟩ := pick_below zero_lt_one hh
  exact (S.starts_lower (p:=t • p) (by rw [rho_scale p ht.le];nlinarith) hp).not_ge hb

theorem seam_peak (hi : i < S.G.n) (hu : rho u = 1) :
    ¬ IsLocalMax S.height (S.G.place i u 1) := by
  intro hm
  have hh := (S.G.place_smooth i u).continuous.continuousAt.eventually hm
  have hz := bump_near S.G.A.ep (Or.inr (le_refl (1:ℝ)))
  obtain ⟨t,ht,ht',hl,hb⟩ := pick_below zero_lt_one (hh.and hz)
  have ha : t ∈ Icc (0:ℝ) 1 := ⟨ht.le,ht'.le⟩
  have he := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  rw [S.height_place hi hu ha,S.height_place hi hu he,hb,
    bump_zero S.G.A.ep (Or.inr le_rfl),zero_mul,mul_zero,sub_zero,sub_zero] at hl
  exact (S.mark_fall i ha he ht').not_ge hl

theorem peak (hp : rho p ≤ s.R) (hm : IsLocalMax S.height p) : p = 0 := by
  rcases le_or_gt (rho p) s.a with h|h
  · exact S.start_peak h hm
  obtain ⟨i,hi,hc⟩ := S.G.annulus_cell h.le hp
  have hr := s.ap.trans h
  have hu := dir_unit hr
  have hz := S.G.place_restore i hr
  have hh : IsLocalMax S.height (S.G.place i (direction p) (S.G.phase i p)) := by rwa [hz]
  rcases lt_or_eq_of_le hc.2 with ha|ha
  · rcases lt_or_eq_of_le hc.1 with hb|hb
    · exact (S.no_cell_peak hi hu ⟨hb,ha⟩ hh).elim
    rw [← hb] at hh
    cases i with
    | zero =>
      have hl := (S.G.phase_nonpos 0 p).mp hb.ge
      rw [S.G.edge_zero] at hl
      exact (h.not_ge hl).elim
    | succ j =>
      have he : S.G.place (j+1) (direction p) 0 = S.G.place j (direction p) 1 := by
        rw [Grid.place,Grid.place,S.G.radius_zero,S.G.radius_one]
      rw [he] at hh
      exact (S.seam_peak (i:=j) (by omega) hu hh).elim
  rw [ha] at hh
  exact (S.seam_peak hi hu hh).elim

end Summit

end Sharp
end Grooves
