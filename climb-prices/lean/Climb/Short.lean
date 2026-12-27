import Climb.Charge
import Climb.Bypass
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

theorem direct_bill (k η i) (ht : t ∈ Icc (0:ℝ) 0.5) :
    land k η i (-0.5,t-1) =
    high η (mark (-1) (-0.5)) (long t) - depth η 0 (long t)*factor η (1-(-0.5)^2/8) t := by
  have hh := layer_mid (by norm_num : |(-0.5:ℝ)| ≤ 1.2) t
  have hl : long t ≤ 0.5 := (long_mono (show t ∈ Icc 0 1 from ⟨ht.1,by linarith [ht.2]⟩)
    (by norm_num) ht.2).trans_eq long_half
  have ha := away k (-0.5) t (long t) (by
    linarith [neg_le_abs (-0.5-centre k (long t)),(centre_range k (long t)).1])
  rw [at_south k η i _ (show t ≤ 1 by linarith [ht.2]),
    chart_raw _ _ _ _ (hh.le.trans hl),hh,raw,ha,one_mul,lift_front _ _ ht.1,
    factor,dial,tilt,pitch]
  ring

theorem back_bill (k η) (ht : t ∈ Icc (0:ℝ) 0.5) :
    land k η false (0,-t-1) =
    high η (mark (-1) 0) (long t) - depth η 1 (long t)*factor η (-1) t := by
  have hh : layer 0 (-t) = long t := by rw [layer_mid (by norm_num),long_abs,abs_neg,← long_abs]
  have hl : long t ≤ 0.5 := (long_mono (show t ∈ Icc 0 1 from ⟨ht.1,by linarith [ht.2]⟩)
    (by norm_num) ht.2).trans_eq long_half
  have hm : depth η (lift true 0 (-t)) (long t) = depth η 1 (long t) := by
    rcases le_or_gt t (1/15) with h|h
    · have hs : long t ≤ 0.1 := by
        rw [long_abs,abs_of_nonneg ht.1]
        linarith [smoothTransition.monotone h,small_step]
      rw [depth_left _ _ hs,depth_left _ _ hs]
    simp [lift,bump_at,window_right h.le]
  rw [at_south k η false _ (show -t ≤ 1 by linarith [ht.1]),
    chart_raw _ _ _ _ (hh.le.trans hl),hh,raw,back _ _ _ (neg_nonpos.mpr ht.1),
    one_mul,Bool.not_false,hm,factor,dial,tilt,pitch]
  ring

theorem direct_step (he : Small η) (k i) :
    Can (land k η i) (-0.5,-1) (-0.5,-0.5) 0.5 (12+90*η) := by
  let γ := fun t : ℝ => ((-0.5:ℝ),t-1)
  have hh := Descent.retime (γ := γ) (v := fun t => t) (f := land k η i)
    (by norm_num : (0:ℝ) ≤ 0.5) (by
      intro t ht
      exact ⟨on_frame (by norm_num [strip]) ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩,le_rfl⟩)
    continuous_id.continuousOn (by
      intro s _ t _ hst
      simp only [span,γ,sub_self,abs_zero,zero_add,sub_sub_sub_cancel_right,
        abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith)
    (approach he (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : |1-(-0.5:ℝ)^2/8| ≤ 1)
      (mark_range okN (by norm_num [strip] : (-0.5:ℝ) ∈ strip)) (f := land k η i ∘ γ)
      (fun _ h => direct_bill k η i h))
  simpa only [γ,zero_sub,show (0.5:ℝ)-1 = -0.5 by ring,sub_zero,mul_zero] using hh

theorem back_step (he : Small η) (k) :
    Can (land k η false) (0,-1) (0,-1.5) 0.5 (12-10*η) := by
  let γ := fun t : ℝ => ((0:ℝ),-t-1)
  have hh := Descent.retime (γ := γ) (v := fun t => t) (f := land k η false)
    (by norm_num : (0:ℝ) ≤ 0.5) (by
      intro t ht
      exact ⟨on_frame (by norm_num [strip]) ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩,le_rfl⟩)
    continuous_id.continuousOn (by
      intro s _ t _ hst
      change |(0:ℝ)-0| + |(-s-1)-(-t-1)| ≤ t-s
      rw [sub_self,abs_zero,zero_add,show -s-1-(-t-1) = t-s by ring,abs_of_nonneg (sub_nonneg.mpr hst)])
    (approach he (by norm_num : (1:ℝ) ∈ Icc 0 1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (mark_range okN (by norm_num [strip] : (0:ℝ) ∈ strip)) (f := land k η false ∘ γ)
      (fun _ h => back_bill k η h))
  simpa only [γ,neg_zero,zero_sub,show (-0.5:ℝ)-1 = -1.5 by ring,sub_zero,
    show 12+90*η-100*η*1 = 12-10*η by ring] using hh

theorem direct (he : Small η) (k i) : fits (land k η i) 4 (412+100*η) := by
  have h := ((row_cost he k i (by norm_num : (-0.5:ℝ) ∈ Icc (-1) 0)).join
    (direct_step he k i)).join (fast_finish he k i)
  rw [show (-0.5:ℝ)+1+0.5+3 = 4 by norm_num] at h
  apply fits_iff.mpr
  apply h.bigger
  unfold mark
  linarith [he.1]

theorem short_walk (he : Small η) (k) : fits (land k η false) 8.2 412 := by
  have h := ((row_cost he k false (by norm_num : (0:ℝ) ∈ Icc (-1) 0)).join
    (back_step he k)).join (bypass he k false)
  rw [show (0:ℝ)+1+0.5+6.7 = 8.2 by norm_num] at h
  apply fits_iff.mpr
  apply h.bigger
  unfold mark
  linarith [he.1]

end Climb.Ring
