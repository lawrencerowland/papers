import Detours.West

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

open Water.Last
local notation "S" => Real.smoothTransition

variable {u x y : ℝ}

theorem low_ground (hx : x ∈ Ioo (-2:ℝ) 2) (hy : y ∈ Ioo (0:ℝ) 2)
    (he : bump (x-east u y) = 0) (h : HasDerivAt (fun z => raw u (x,z)) 0 y) : False := by
  obtain ⟨a,ha,hd⟩ := step_deriv_pos (show y/2 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have ht := (((hd.comp y ((hasDerivAt_id' y).div_const 2)).const_mul 400).const_sub 400).const_mul
    (taper x)
  have hc := contact h ht (by
    rw [right_side _ _ hy.1.le,ground_right hy.1.le,he,mul_zero,add_zero];rfl) (by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      change taper x * (400-400*S (z/2)) ≤ raw u (x,z)
      rw [right_side _ _ hz.1.le,ground_right hz.1.le]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (extra_pos hz).le (bump_bound _).1)) (taper_pos hx).le)
  nlinarith [mul_pos (taper_pos hx) ha]

theorem east_stationary (hy : y ∈ Ioo (0:ℝ) 2) (he : bump (x-east u y) ≠ 0)
    (h : HasDerivAt (fun z => raw u (z,y)) 0 x) : x = east u y := by
  by_contra hn
  have hi : 0 < 1-256*(x-east u y)^2 := lt_of_not_ge fun hm =>
    he (smoothTransition.zero_of_nonpos hm)
  obtain ⟨a,ha,hd⟩ := step_deriv_pos (show 1-256*(x-east u y)^2 ∈ Ioo (0:ℝ) 1 from
    ⟨hi,by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]⟩)
  have ht := ((((hasDerivAt_id' x).sub_const (east u y)).pow 2).const_mul 256).const_sub 1
  have hv := ((hd.comp x ht).const_mul (extra y)).const_add (foot y)
  have hh : HasDerivAt (fun z => foot y+extra y*bump (z-east u y)) 0 x := by
    apply h.congr_of_eventuallyEq
    have hc : Continuous (fun z => bump (z-east u y)) := by unfold bump;fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (x:=x) (compl_singleton_mem_nhds he)]
      with z hz
    rw [right_side _ _ hy.1.le,taper_at (east_bdd u y)
      (show bump (z-east u y) ≠ 0 from hz),one_mul]
  have hh' := hh.unique hv
  have hp := (extra_pos hy).ne'
  simp [hp,ha.ne',sub_ne_zero.mpr hn] at hh'

theorem along_east (hy : y ∈ Ioo (1:ℝ) 2)
    (h : HasDerivAt (fun z => raw u (east u y,z)) 0 y) : False := by
  have hh : HasDerivAt (fun z => 800-800*S (z-1)) 0 y := by
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    have hw : east u y = east u z := by
      rw [east_fixed _ (by linarith [hy.1] : 1/64 ≤ y),
        east_fixed _ (by linarith [hz.1] : 1/64 ≤ z),
        smoothTransition.one_of_one_le (by linarith [hy.1] : 1 ≤ 2*y-1),
        smoothTransition.one_of_one_le (by linarith [hz.1] : 1 ≤ 2*z-1)]
    rw [hw,east_top u (by linarith [hz.1] : 0 ≤ z),level_d (Ioo_subset_Icc_self hz)]
  obtain ⟨a,ha,hd⟩ := step_deriv_pos (show y-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have ht := ((hd.comp y ((hasDerivAt_id' y).sub_const 1)).const_mul 800).const_sub 800
  have he := hh.unique ht
  linarith

theorem east_regular (hx : x ∈ Ioo (-2:ℝ) 2) (hy : y ∈ Ioo (0:ℝ) 2)
    (hb : raw u (x,y) < 400) : fderiv ℝ (raw u) (x,y) ≠ 0 := by
  intro hh
  obtain ⟨ha,hd⟩ := sides hh
  by_cases he : bump (x-east u y) = 0
  · exact low_ground hx hy he hd
  have hn := east_stationary hy he ha
  subst x
  rw [east_top _ hy.1.le] at hb
  rcases lt_or_ge 1 y with hm|hm
  · exact along_east ⟨hm,hy.2⟩ hd
  rw [level_c ⟨hy.1.le,hm⟩] at hb
  linarith [smoothTransition.nonneg (4*y),smoothTransition.nonneg y]

theorem regular {p : Plane} (hp : p ∈ frame) (hs : raw u p ∈ Ioo (0:ℝ) 400) :
    fderiv ℝ (raw u) p ≠ 0 := by
  have hh : p ∈ Sard.inner := by
    by_contra hn
    exact hs.1.ne' ((Last.valid u).rim p hp hn)
  obtain ⟨x,y⟩ := p
  rcases le_or_gt y 0 with h|h
  · exact west_regular hh.1 ⟨hh.2.1,h⟩ hs.2
  exact east_regular hh.1 ⟨h,hh.2.2⟩ hs.2

end Jump
end Detours
