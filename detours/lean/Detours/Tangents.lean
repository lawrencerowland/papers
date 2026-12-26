import Detours.Catalogue

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

open Water.Last

variable {u x y : ℝ}

theorem sides (h : fderiv ℝ (raw u) (x,y) = 0) :
    HasDerivAt (fun z => raw u (z,y)) 0 x ∧ HasDerivAt (fun z => raw u (x,z)) 0 y := by
  have hf : HasFDerivAt (raw u) 0 (x,y) :=
    h ▸ ((Last.smooth u).differentiable (by norm_num) (x,y)).hasFDerivAt
  exact ⟨hf.comp_hasDerivAt x (l:=raw u) (l':=0) ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)),
    hf.comp_hasDerivAt y (l:=raw u) (l':=0) ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))⟩

theorem contact {g h : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g 0 x) (hh : HasDerivAt h d x)
    (he : h x = g x) (hdom : ∀ᶠ z in 𝓝 x, h z ≤ g z) : d = 0 := by
  have hm : IsLocalMax (h-g) x := by
    filter_upwards [hdom] with z hz
    simpa [Pi.sub_apply,he] using sub_nonpos.mpr hz
  simpa only [sub_zero] using hm.hasDerivAt_eq_zero (hh.sub hg)

theorem taper_deriv (x : ℝ) :
    HasDerivAt taper
      (deriv smoothTransition ((25/36)*(4-x^2))*((25/36)*(-(2*x)))) x := by
  have hh := (((hasDerivAt_id' x).pow 2).const_sub 4).const_mul (25/36)
  have hs := ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable (by simp)
    ((25/36)*(4-x^2))).hasDerivAt
  have h := hs.comp x hh
  norm_num at h ⊢
  exact h

theorem taper_toward (x w : ℝ) (hw : |w| ≤ 1) :
    deriv taper x * (x-w) ≤ 0 := by
  by_cases he : |x| ≤ 8/5
  · have hm : IsLocalMax taper x := by
      apply Eventually.of_forall
      intro t
      rw [taper_full he]
      exact smoothTransition.le_one _
    rw [hm.deriv_eq_zero,zero_mul]
  rw [(taper_deriv x).deriv,mul_assoc]
  apply mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl;norm_num at he) with h|h
  · rw [abs_of_neg h] at he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h.le) (by
      linarith [(abs_le.mp hw).1] : x-w ≤ 0)]
  rw [abs_of_pos h] at he
  nlinarith [mul_nonneg h.le (show 0 ≤ x-w by linarith [(abs_le.mp hw).2])]

theorem rim_slope (hx : x ∈ Ioo (-2:ℝ) 2) (ht : taper x < 1) :
    deriv taper x ≠ 0 := by
  have hi : (25/36)*(4-x^2) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨by nlinarith [hx.1,hx.2],lt_of_not_ge (fun h => ?_)⟩
    exact ht.ne (smoothTransition.one_of_one_le h)
  have hn : x ≠ 0 := by rintro rfl;norm_num at hi
  rw [(taper_deriv x).deriv]
  exact mul_ne_zero (step_speed hi).ne' (by simp [hn])

end Jump
end Detours
