import Grooves.Seam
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

theorem first_arc (hu : rho u = 1) : InsideArc S.height s.R 0 (S.seam 0 u) := by
  let γ : ℝ → Plane := fun t => (t*s.a) • u
  have hrad (t) (ht : t ∈ Icc (0:ℝ) 1) : rho (γ t) = t*s.a := by
    unfold γ
    rw [rho_scale _ (mul_nonneg ht.1 s.ap.le),hu,mul_one]
  have hb (t) (ht : t ∈ Icc (0:ℝ) 1) : rho (γ t) ≤ s.a := by
    rw [hrad t ht];exact mul_le_of_le_one_left s.ap.le ht.2
  refine ⟨γ,by unfold γ;fun_prop,by simp [γ],by simp [γ,seam,S.G.edge_zero],
    fun t ht => (hb t ht).trans s.aR.le,?_⟩
  intro a ha b hh h
  rcases lt_or_eq_of_le h with hl|rfl
  · exact (S.starts_lower (p:=γ a) (q:=γ b) (by
      rw [hrad a ha,hrad b hh];exact mul_lt_mul_of_pos_right hl s.ap) (hb b hh)).le
  exact le_rfl

def gate (i : ℕ) := S.G.A.tip (S.G.index i)
theorem gate_unit (i : ℕ) : rho (S.gate i) = 1 := S.G.A.tip_unit (S.G.finite_index i)

theorem gate_height (hi : i < S.G.n) (ht : t ∈ Icc (0:ℝ) 1) :
    S.height (S.G.place i (S.gate i) t) = S.base (S.G.mark i t) := by
  rw [S.height_place hi (S.gate_unit i) ht,gate,S.G.A.tip_full (S.G.finite_index i),
    sub_self,mul_zero,mul_zero,sub_zero]

theorem gate_arc (hi : i < S.G.n) :
    InsideArc S.height s.R (S.seam i (S.gate i)) (S.seam (i+1) (S.gate i)) := by
  refine ⟨S.G.place i (S.gate i),S.G.place_smooth i _,S.place_zero _ _,S.place_one _ _,
    fun t ht => (S.G.cell_annulus hi (S.G.place_in i (S.gate_unit i) ht)).2,?_⟩
  intro a ha b hb h
  rw [Function.comp_apply,Function.comp_apply,S.gate_height hi ha,S.gate_height hi hb]
  rcases lt_or_eq_of_le h with hl|rfl
  · exact (S.mark_fall i ha hb hl).le
  exact le_rfl

theorem seam_path (hi : i ≤ S.G.n) (hu : rho u = 1) :
    InsidePath S.height s.R 0 (S.seam i u) := by
  induction i generalizing u with
  | zero => exact Relation.ReflTransGen.single (S.first_arc hu)
  | succ i ih =>
    have hw := ih (by omega) (S.gate_unit i)
    exact (hw.tail (S.gate_arc hi)).tail (S.seam_arc hi (S.gate_unit i) hu)

theorem exits (h : rho p = s.R) : InsidePath S.height s.R 0 p := by
  have hp := s.Rp.trans_eq h.symm
  have hh := S.seam_path le_rfl (dir_unit hp)
  rw [seam,S.G.edge_end,← h,dir_restore hp,h] at hh
  exact hh

def disc : Dome s where
  F := S.height
  smooth := S.height_smooth
  slope := S.slope
  top := S.top
  le := S.height_le
  raised _ := S.raised
  peak _ := S.peak
  outside _ := S.outside
  collar _ _ := S.collar
  strict _ _ := S.strict
  tolerance := S.tolerance
  exits _ := S.exits
  z := S.G.z
  cont := S.G.z_cont
  origin := (S.G.z_inner (rho_origin.trans_le s.Rp.le)).trans S.G.gauge_zero
  ext _ := S.G.z_outer
  inner _ h := (S.G.z_inner h.le).trans_lt (S.G.gauge_lt h)
  rim_high _ h := by
    rw [S.rim h]
    linarith [S.base_ge (right_mem_Icc.mpr s.Rp.le),s.hp]
  κ := S.κ
  nonneg := S.kp.le
  small := S.small
  n := S.G.n
  h := S.G.h
  amplitude := S.G.enough
  rim := S.G.tick
  pit i := S.G.mark i (1/2)
  first := (S.tick_pos 0).le
  last := ⟨(S.tick_pos _).le,S.G.tick_last.le⟩
  order i _ := S.G.mark_bounds i _
  high _ hi _ := S.high hi
  low _ hi _ := S.low hi

end Summit

end Sharp
end Grooves
