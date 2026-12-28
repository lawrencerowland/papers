import Grooves.Heights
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

theorem tick_pos (i : ℕ) : 0 < S.G.tick i :=
  (S.G.pitch_pos.trans_eq S.G.tick_zero.symm).trans_le
    (S.G.tick_strict.monotone (Nat.zero_le _))

theorem mark_pos (i : ℕ) (t : ℝ) : 0 < S.G.mark i t :=
  (S.tick_pos i).trans_le (S.G.mark_bounds i t).1

theorem mark_fall (i : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x < y) :
    S.base (S.G.mark i y) < S.base (S.G.mark i x) :=
  S.base_anti (S.mark_pos _ _).le (S.G.mark_strict _ hx hy h)

theorem mark_deriv (i : ℕ) (t : ℝ) :
    HasDerivAt (S.G.mark i) (S.G.pitch*deriv (rise 1) t) t :=
  (((rise_smooth 1).differentiable (by simp) t).hasDerivAt.const_add
    (1+(i:ℝ))).const_mul _

theorem weight_at_max (hi : i < S.G.n) (hu : rho u = 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hm : IsLocalMax S.height (S.G.place i u t)) (hb : 0 < bump S.G.A.e t) :
    S.G.A.opening (S.G.index i) u = 1 := by
  apply S.G.A.opening_max (S.G.finite_index _) hu
  filter_upwards [(S.G.place_cont i t).continuousAt.eventually hm] with v hv
  intro hv'
  rw [S.height_place hi hu ht,S.height_place hi hv' ht] at hv
  apply le_of_mul_le_mul_left _ (mul_pos S.G.hp hb)
  linarith only [hv]

theorem vanishing_term (hi : i < S.G.n) (hu : rho u = 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hm : IsLocalMax S.height (S.G.place i u t)) :
    deriv (bump S.G.A.e) t*(1-S.G.A.opening (S.G.index i) u) = 0 := by
  rcases lt_or_eq_of_le (bump_bounds S.G.A.ep t).1 with hb|hb
  · rw [S.weight_at_max hi hu ht hm hb,sub_self,mul_zero]
  have hh : IsLocalMin (bump S.G.A.e) t :=
    Eventually.of_forall (fun x => hb.symm.trans_le (bump_bounds S.G.A.ep x).1)
  rw [hh.deriv_eq_zero,zero_mul]

theorem no_cell_peak (hi : i < S.G.n) (hu : rho u = 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    ¬ IsLocalMax S.height (S.G.place i u t) := by
  intro hm
  have hh := hm.comp_continuous (g:=S.G.place i u) (S.G.place_smooth i u).continuous.continuousAt
  have he : S.height ∘ S.G.place i u =ᶠ[𝓝 t] fun v =>
      S.base (S.G.mark i v)-S.G.h*(bump S.G.A.e v*(1-S.G.A.opening (S.G.index i) u)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
    exact S.height_place hi hu (Ioo_subset_Icc_self hv)
  have ha := ((((S.mark_deriv i t).pow 2).const_mul S.κ).const_sub (800:ℝ))
  have hb := ((((bump_smooth S.G.A.e).differentiable (by simp) t).hasDerivAt).mul_const
    (1-S.G.A.opening (S.G.index i) u)).const_mul S.G.h
  have hd := (hh.congr he).hasDerivAt_eq_zero (ha.sub hb)
  rw [S.vanishing_term hi hu (Ioo_subset_Icc_self ht) hm,mul_zero,sub_zero,neg_eq_zero] at hd
  have := S.kp
  have := S.mark_pos i t
  have := S.G.pitch_pos
  have := rise_pos zero_lt_one le_rfl ht
  exact (ne_of_gt (by positivity)) hd

end Summit

end Sharp
end Grooves
