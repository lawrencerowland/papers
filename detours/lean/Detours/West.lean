import Detours.Tangents

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

open Water.Last
local notation "S" => Real.smoothTransition

variable {u x y : ℝ}

theorem west_stationary (hx : x ∈ Ioo (-2:ℝ) 2) (hy : y ∈ Ioo (-2:ℝ) 0)
    (h : HasDerivAt (fun z => raw u (z,y)) 0 x) : x = west y := by
  have hw := (((hasDerivAt_id' x).sub_const (west y)).pow 2).const_mul (S (-y))
  have ha := ((hw.div_const 80).const_sub 1).const_mul (level y)
  have ht : HasDerivAt taper (deriv taper x) x := by rw [(taper_deriv x).deriv];exact taper_deriv _
  have hg : HasDerivAt (fun z => taper z * (level y*factor z y)) 0 x :=
    h.congr_of_eventuallyEq (Eventually.of_forall (fun z => (left_side u z hy.2.le).symm))
  have hd := hg.unique (ht.mul ha)
  change (0:ℝ) = deriv taper x * (level y * factor x y) +
      taper x * (level y * (-(S (-y) * ((2:ℕ) * (x-west y)^(2-1) * 1)/80))) at hd
  have hy' : 0 < level y := by
    rw [level,extra_off hy.2.le,add_zero];exact foot_pos ⟨hy.1,by linarith [hy.2]⟩
  have hl : 0 < factor x y := lt_of_lt_of_le (by norm_num)
    (factor_ge (Ioo_subset_Icc_self hx) y)
  have hp := mul_nonpos_of_nonpos_of_nonneg (taper_toward x _ (west_bdd y)) (mul_pos hy' hl).le
  by_contra hn
  have hi := mul_pos (mul_pos (mul_pos (taper_pos hx) hy')
    (smoothTransition.pos_of_pos (neg_pos.mpr hy.2))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  norm_num at hd
  linarith [congrArg (fun t => t*(x-west y)) hd]

theorem along_west (hy : y ∈ Ioo (-2:ℝ) (-1))
    (h : HasDerivAt (fun z => raw u (west y,z)) 0 y) : False := by
  have hh : HasDerivAt (fun z => 800-800*S (-z-1)) 0 y := by
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    have hw : west y = west z := by
      rw [west,west,smoothTransition.one_of_one_le (by linarith [hy.2] : 1 ≤ -2*y),
        smoothTransition.one_of_one_le (by linarith [hz.2] : 1 ≤ -2*z)]
    rw [hw,west_top u (by linarith [hz.2] : z ≤ 0),level_a (Ioo_subset_Icc_self hz)]
  obtain ⟨a,ha,hd⟩ := step_deriv_pos (show -y-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith [hy.2],by linarith [hy.1]⟩)
  have ht := ((hd.comp y ((hasDerivAt_id' y).neg.sub_const 1)).const_mul 800).const_sub 800
  have he := hh.unique ht
  linarith

theorem west_regular (hx : x ∈ Ioo (-2:ℝ) 2) (hy : y ∈ Ioc (-2:ℝ) 0)
    (hb : raw u (x,y) < 400) : fderiv ℝ (raw u) (x,y) ≠ 0 := by
  intro hh
  obtain ⟨ha,hd⟩ := sides hh
  rcases hy.2.eq_or_lt with rfl|hy'
  · have h₀ : ∀ z, raw u (z,0) = taper z * 400 := by
      intro z
      rw [left_side u _ le_rfl,pass_row,show factor z 0 = 1 by simp [factor],mul_one]
    rw [h₀] at hb
    have hw : HasDerivAt (fun z => taper z * 400) 0 x :=
      ha.congr_of_eventuallyEq (Eventually.of_forall fun z => (h₀ z).symm)
    have ht : HasDerivAt taper (deriv taper x) x := by rw [(taper_deriv x).deriv];exact taper_deriv _
    exact rim_slope hx (by linarith) (by linarith [hw.unique (ht.mul_const 400)])
  have he := west_stationary hx ⟨hy.1,hy'⟩ ha
  subst x
  rw [west_top _ hy.2] at hb
  rcases lt_or_ge y (-1) with hm|hm
  · exact along_west ⟨hy.1,hm⟩ hd
  rw [level_b ⟨hm,hy.2⟩] at hb
  linarith [smoothTransition.nonneg (-y)]

end Jump
end Detours
