import Detours.CommonRecord

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Water.Wrap Ridge
local notation "S" => Real.smoothTransition
variable {w : ℝ → ℝ} {x y : ℝ}

theorem low_row (hx : x ∈ Ioo (-2:ℝ) 2) (hy : y ∈ Ioo (0:ℝ) 2)
    (he : bump (x-east (w y) y) = 0) (h : HasDerivAt (fun z => raw (w z) (x,z)) 0 y) : False := by
  obtain ⟨a,ha,hd⟩ := step_deriv_pos (show y/2 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have ht := (((hd.comp y ((hasDerivAt_id' y).div_const 2)).const_mul 400).const_sub 400).const_mul
    (taper x)
  have hc := contact h ht (by
    rw [right_side _ _ hy.1.le,ground_right hy.1.le,he,mul_zero,add_zero];rfl) (by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      change taper x * (400-400*S (z/2)) ≤ raw (w z) (x,z)
      rw [right_side _ _ hz.1.le,ground_right hz.1.le]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (extra_pos hz).le (bump_bound _).1)) (taper_pos hx).le)
  nlinarith [mul_pos (taper_pos hx) ha]

theorem original_gradient (hw : Works w) {p : Plane} (hp : p ∈ frame)
    (hs : base w p ∈ Ioo (0:ℝ) 400) : fderiv ℝ (base w) p ≠ 0 := by
  have hi : p ∈ Sard.inner := by
    by_contra hn
    exact hs.1.ne' ((Ridge.admissible hw).rim p hp hn)
  obtain ⟨x,y⟩ := p
  intro hh
  by_cases he : y < 0 ∨ 1/64 < y
  · have hn : frame ∈ 𝓝 (x,y) := mem_of_superset (inner_open.mem_nhds hi) inner_sub
    have ha := frozen (w:=w) (x:=x) he
    rw [nhdsWithin_eq_nhds.2 hn] at ha
    rw [ha.fderiv_eq] at hh
    rw [ha.eq_of_nhds] at hs
    exact regular hp hs hh
  have hf : HasFDerivAt (base w) 0 (x,y) :=
    hh ▸ (hw.smooth.differentiable (by norm_num) (x,y)).hasFDerivAt
  have ha : HasDerivAt (fun z => raw (w y) (z,y)) 0 x :=
    hf.comp_hasDerivAt x (l:=base w) (l':=0)
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hb : raw (w y) (x,y) < 400 := hs.2
  have hx : x ∈ Ioo (-2:ℝ) 2 := hi.1
  push_neg at he
  rcases he.1.eq_or_lt with h0|h0
  · subst y
    have hw₀ (z : ℝ) : raw (w 0) (z,0) = taper z * 400 := by
      rw [left_side _ _ le_rfl,pass_row,show factor z 0 = 1 by simp [factor],mul_one]
    rw [hw₀] at hb
    have hh' : HasDerivAt (fun z => taper z * 400) 0 x :=
      ha.congr_of_eventuallyEq (Eventually.of_forall fun z => (hw₀ z).symm)
    have ht : HasDerivAt taper (deriv taper x) x := by rw [(taper_deriv x).deriv];exact taper_deriv _
    exact rim_slope hx (by linarith) (by linarith [hh'.unique (ht.mul_const 400)])
  have hy : y ∈ Ioo (0:ℝ) 2 := ⟨h0,hi.2.2⟩
  by_cases hz : bump (x-east (w y) y) = 0
  · exact low_row hx hy hz (hf.comp_hasDerivAt y (l:=base w) (l':=0)
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))
  have h := east_stationary hy hz ha
  rw [h,east_top _ h0.le,level_c (show y ∈ Icc (0:ℝ) 1 from ⟨h0.le,by linarith [he.2]⟩)] at hb
  linarith [smoothTransition.nonneg (4*y),smoothTransition.nonneg y]

theorem land_rises (hw : Works w) : responsive (land w) := by
  intro s hs D hD a ha
  have he : critical (land w) s = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro p ⟨hp,hp',hg⟩
    have he := wrap.critical (hw.smooth.comp Last.across.smooth) hg
    exact original_gradient hw (Last.across.into (wrap.into hp))
      (show land w p ∈ Ioo (0:ℝ) 400 by rwa [hp']) (Last.across.critical hw.smooth he)
  have h : Nonempty (Trip (allow (land w) s (critical (land w) s)) P Q D) := by
    rw [allow,he,diff_empty];exact hD
  exact improve (valid_land hw) hs.1 h.some ha

end Collection
end Detours
