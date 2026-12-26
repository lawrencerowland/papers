import Water.Turning

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Movie
open Paired Paired.Sard

open Last SixCases LocalView Metric

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : Lifted → V} {p : Domain}

def step (k : ℕ) (Φ : Lifted → V) (w : Lifted) : Domain →L[ℝ] V :=
  (fderiv ℝ Φ w).comp (velocity w) + dt.smulRight ((-(k:ℝ)*w.1.2.1) • Φ w)

theorem next_smooth (k : ℕ) (hs : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (step k Φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hs.fderiv_right (by simp)
  exact (hd.clm_comp velocity_smooth).add (contDiff_const.smulRight
    ((show ContDiff ℝ ∞ (fun w : Lifted => -(k:ℝ)*w.1.2.1) by fun_prop).smul hs))

theorem next_masked (k : ℕ) (hz : masked Φ) : masked (step k Φ) := by
  have h {U : Set Lifted} (ho : IsOpen U) (hv : ∀ w ∈ U, Φ w = 0) (p : Lifted) (hp : p ∈ U) :
      step k Φ p = 0 := by
    apply ContinuousLinearMap.ext; intro v
    simp [step,zero_on_open ho hv hp,hv _ hp]
  exact ⟨h (U := {w | w.2 < 0}) (isOpen_lt (by fun_prop) continuous_const) hz.1,
    h (U := {w | 2 < w.1.1.2}) (isOpen_lt continuous_const (by fun_prop)) hz.2⟩

theorem derivative (k : ℕ) (hs : ContDiff ℝ ∞ Φ) (hz : masked Φ) (p : Domain) :
    HasFDerivAt (scaled k Φ) (scaled (k+2) (step k Φ) p) p := by
  rcases lt_trichotomy p.1 0 with hp|hp|hp
  · rw [scaled,if_neg hp.not_gt]
    apply (hasFDerivAt_const (0 : V) p).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (gt_mem_nhds hp)] with u hu
    exact if_neg (not_lt.mpr (le_of_lt hu))
  · rw [scaled,if_neg (not_lt.mpr hp.le)]
    exact slope_at_zero k hs hz hp
  have hd := (hs.differentiable (by simp) (point p)).hasFDerivAt.comp p (point_rate hp.ne')
  have hh := (inv_rate k hp.ne').smul hd
  have he : scaled k Φ =ᶠ[𝓝 p] (fun z : Domain => z.1⁻¹^k) • (Φ ∘ point) := by
    filter_upwards [continuous_fst.continuousAt (lt_mem_nhds hp)] with u hu
    exact if_pos hu
  rw [scaled,if_pos hp]
  convert hh.congr_of_eventuallyEq he using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [step,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul,
    Function.comp_apply,pow_add,show (point p).1.2.1 = p.1 from rfl,smul_eq_mul]
  module

theorem every_order (k n : ℕ) (hs : ContDiff ℝ ∞ Φ) (hz : masked Φ) :
    ContDiff ℝ n (scaled k Φ) := by
  induction n generalizing k V with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (scaled k Φ)
      from fun p => (derivative k hs hz p).differentiableAt).continuous
  | succ n ih =>
    rw [show ((n+1:ℕ) : WithTop ℕ∞) = n+1 from rfl]
    refine contDiff_succ_iff_fderiv.mpr
      ⟨fun p => (derivative k hs hz p).differentiableAt,by simp,?_⟩
    rw [funext fun p => (derivative k hs hz p).fderiv]
    exact ih (k+2) (next_smooth k hs) (next_masked k hz)

theorem unscaled (hs : ContDiff ℝ ∞ Φ) (hz : masked Φ) :
    ContDiff ℝ ∞ (fun p : Domain => if 0 < p.1 then Φ (point p) else 0) := by
  have h : ContDiff ℝ ∞ (scaled 0 Φ) := contDiff_infty.mpr fun n => every_order 0 n hs hz
  unfold scaled at h
  simpa only [pow_zero,one_smul] using h

end Water.Movie
