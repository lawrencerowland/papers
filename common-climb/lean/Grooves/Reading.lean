import Grooves.Gauge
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

theorem sum_cell {n : ℕ} (hi : i < n) (hc : G.InCell i p) :
    (∑ j ∈ Finset.range n, G.stepUp j p) = (i:ℝ)+rise 1 (G.phase i p) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|heq
    · rw [ih hl,stepUp,rise_lo zero_lt_one (G.later hc hl),add_zero]
    subst n
    have he : (∑ j ∈ Finset.range i, G.stepUp j p) = (i:ℝ) := by
      calc
        _ = ∑ _j ∈ Finset.range i, (1:ℝ) := Finset.sum_congr rfl
          (fun _ hj => rise_hi zero_lt_one (G.earlier hc (Finset.mem_range.mp hj)))
        _ = _ := by simp
    rw [he];rfl

theorem gauge_cell (hi : i < G.n) (hc : G.InCell i p) :
    G.gauge p = G.mark i (G.phase i p) := by
  rw [gauge,G.sum_cell hi hc,level_one (G.cell_annulus hi hc).1,← add_assoc];rfl

theorem gauge_initial (hp : rho p ≤ s.a) : G.gauge p ≤ G.tick 0 := by
  rw [G.gauge_inner hp,G.tick_zero]
  exact mul_le_of_le_one_right G.pitch_pos.le (rise_bounds zero_lt_one _).2

theorem gauge_nn (p : Plane) : 0 ≤ G.gauge p :=
  mul_nonneg G.pitch_pos.le (add_nonneg (rise_bounds zero_lt_one _).1
    (Finset.sum_nonneg (fun _ _ => (rise_bounds zero_lt_one _).1)))

theorem mark_inside (i : ℕ) (ht : t ∈ Ioo (0:ℝ) 1) :
    G.tick i < G.mark i t ∧ G.mark i t < G.tick (i+1) := by
  rw [← G.mark_zero,← G.mark_one]
  have hh := Ioo_subset_Icc_self ht
  exact ⟨G.mark_strict i (left_mem_Icc.mpr zero_le_one) hh ht.1,
    G.mark_strict i hh (right_mem_Icc.mpr zero_le_one) ht.2⟩

theorem gauge_lt (hp : rho p < s.R) : G.gauge p < s.R := by
  rcases le_total (rho p) s.a with h|h
  · exact (G.gauge_initial h).trans_lt ((G.tick_strict G.np).trans_eq G.tick_last)
  obtain ⟨i,hi,hc⟩ := G.annulus_cell h hp.le
  rw [G.gauge_cell hi hc]
  have hu := (G.mark_bounds i (G.phase i p)).2
  rcases lt_or_eq_of_le (show i+1 ≤ G.n from hi) with hh|hh
  · exact hu.trans_lt ((G.tick_strict hh).trans_eq G.tick_last)
  have ht : G.phase i p < 1 := lt_of_not_ge fun ha => by
    have he := (G.phase_ge _ _).mp ha
    rw [hh,G.edge_end] at he
    exact hp.not_ge he
  have hl := G.mark_strict i hc (right_mem_Icc.mpr zero_le_one) ht
  rw [G.mark_one,hh,G.tick_last] at hl
  exact hl

theorem gauge_le (p : Plane) : G.gauge p ≤ s.R := by
  rcases lt_or_ge (rho p) s.R with h|h
  · exact (G.gauge_lt h).le
  exact (G.gauge_outer h).le

def z (p : Plane) := G.gauge p+max 0 (rho p-s.R)

@[fun_prop] theorem z_cont : Continuous G.z :=
  G.gauge_smooth.continuous.add (continuous_const.max (rho_cont.sub continuous_const))

theorem z_inner (hp : rho p ≤ s.R) : G.z p = G.gauge p := by
  rw [z,max_eq_left (sub_nonpos.mpr hp),add_zero]

theorem z_outer (hp : s.R ≤ rho p) : G.z p = rho p := by
  rw [z,max_eq_right (sub_nonneg.mpr hp),G.gauge_outer hp,add_sub_cancel]

theorem z_in (h : G.z p ≤ s.R) : rho p ≤ s.R := by
  by_contra! ht
  rw [G.z_outer ht.le] at h
  exact ht.not_ge h

theorem depth_tick (he : G.gauge p = G.tick i) : G.depth p = 0 := by
  rcases le_total (rho p) s.a with h|h
  · exact G.depth_inner h
  rcases le_total s.R (rho p) with hr|hr
  · exact G.depth_outer hr
  obtain ⟨j,hj,hc⟩ := G.annulus_cell h hr
  rw [G.depth_cell hj hc]
  apply G.dip_off
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := G.mark_inside j (show G.phase j p ∈ Ioo (0:ℝ) 1 from hh)
  rw [G.gauge_cell hj hc] at he
  have hlt := G.tick_strict.lt_iff_lt.mp (h₁.trans_eq he)
  have hgt := G.tick_strict.lt_iff_lt.mp (he.symm.trans_lt h₂)
  omega

theorem depth_mark (hi : i < G.n) (he : G.gauge p = G.mark i (1/2)) :
    G.depth p+G.depth (reflect p) = 2*G.h := by
  have hm := G.mark_inside i (show (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 by norm_num)
  have hl : s.a ≤ rho p := by
    by_contra! h
    have hh := (G.gauge_initial h.le).trans (G.tick_strict.monotone (Nat.zero_le i))
    exact hm.1.not_ge (he.symm.trans_le hh)
  have hu : rho p ≤ s.R := by
    by_contra! h
    have hh := G.tick_strict.monotone (show i+1 ≤ G.n from hi)
    rw [G.gauge_outer h.le,← G.tick_last] at he
    exact hm.2.not_ge (hh.trans_eq he)
  obtain ⟨j,hj,hc⟩ := G.annulus_cell hl hu
  rw [G.gauge_cell hj hc] at he
  have h₁ := G.mark_bounds j (G.phase j p)
  have h₂ := G.tick_strict.lt_iff_lt.mp (h₁.1.trans_lt (he.trans_lt hm.2))
  have h₃ := G.tick_strict.lt_iff_lt.mp (hm.1.trans_le (he.symm.trans_le h₁.2))
  obtain rfl : j = i := by omega
  have ht := (G.mark_strict j).injOn hc (by norm_num) he
  rw [G.depth_pair hj hc,ht,bump_mid G.A.ep,mul_one]

end Grid

end Sharp
end Grooves
