import Detours.BankAlong

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L : ℝ → ℝ} {N : Plan} {x y z c : ℝ}

theorem beside (hL : Slider L) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (plain N L) frame (x,y)) (hy : y ∈ Ioc (0:ℝ) (1/32))
    (h : crown N L y x = 0) : broad (swing N y) x = 1 := by
  have hn := nonempty_profile hL hz hm hy
  unfold crown at h
  rw [profile,h,mul_zero,add_zero] at hn
  have hg := (base_nn y).lt_of_ne (left_ne_zero_of_mul hn).symm
  have hv := right_ne_zero_of_mul hn
  by_contra! hu
  obtain ⟨t,ht,hb⟩ := inward hL hz hm hy (swing_bound N y)
  have hs := mul_lt_mul_of_pos_left (closer_broad hv hu ht) hg
  rw [profile,profile,h,mul_zero,add_zero] at hb
  exact hs.not_ge ((le_add_of_nonneg_right (mul_nonneg (rest_gt hy).le
    (smoothTransition.nonneg _))).trans hb)

theorem stays (N : Plan) (hu : broad (swing N y) x = 1) (z : ℝ) :
    broad (swing N z) (x - swing N y + swing N z) = 1 ∧
    |x - swing N y + swing N z| ≤ 3/16 := by
  refine ⟨by unfold broad at *;rwa [add_sub_cancel_right],?_⟩
  have hs := swing_bound N z
  unfold Descent.amplitude at hs
  linarith [broad_in (ne_zero_of_eq_one hu),abs_add_le (x-swing N y) (swing N z)]

theorem must_reach_crown (hL : Slider L) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (plain N L) frame (x,y)) (hy : y ∈ Ioc (0:ℝ) (1/32)) :
    crown N L y x ≠ 0 := by
  intro h
  have hu := beside hL hz hm hy h
  have ht : y < 1/64 := by
    by_contra! ht
    have hb := broad_in (ne_zero_of_eq_one hu)
    rw [swing_zero N (by linarith),sub_zero] at hb
    apply (show crown N L y x ≠ 0 from ?_) h
    rw [crown,wmax _ ht,small_top _ _ hy.2,swing_zero N (by linarith),mul_zero,narrow,sub_zero]
    apply (smoothTransition.pos_of_pos _).ne'
    nlinarith [sq_abs x,abs_nonneg x]
  let g (z : ℝ) := (x - swing N y + swing N z,z)
  have hc : ContinuousAt g y :=
    (continuousAt_const.add (swing_cont N hy.1)).prodMk continuousAt_id
  have hh : Tendsto g (𝓝[>] y) (𝓝[frame] (x,y)) := by
    have he : g y = (x,y) := by simp [g]
    refine tendsto_nhdsWithin_iff.mpr ⟨he ▸ hc.continuousWithinAt,?_⟩
    filter_upwards [Ioo_mem_nhdsGT ht] with z hz
    have hr := abs_le.mp (stays N hu z).2
    exact in_square ⟨by linarith [hr.1],by linarith [hr.2]⟩
      ⟨by linarith [hy.1,hz.1],by linarith [hz.2]⟩
  obtain ⟨z,hz',hb⟩ := ((show ∀ᶠ z in 𝓝[>] y, z ∈ Ioo y (1/64) from Ioo_mem_nhdsGT ht).and
    (hh.eventually hm)).exists
  have hv : z ∈ Icc (0:ℝ) (1/64) := ⟨(hy.1.trans hz'.1).le,hz'.2.le⟩
  have ha : |x| ≤ 3/16 := profile_in hL hy.2 (nonempty_profile hL hz hm hy)
  obtain ⟨hu',ha'⟩ := stays N hu z
  change plain N L (x - swing N y + swing N z,z) ≤ plain N L (x,y) at hb
  rw [upper_row L hv hu' ha',upper_row L ⟨hy.1.le,ht.le⟩ hu ha,h,mul_zero] at hb
  have hs := step_strict ⟨hy.1.le,by linarith⟩ ⟨hv.1,by linarith [hv.2]⟩ hz'.1
  have hw : 0 ≤ crown N L z (x - swing N y + swing N z) := smoothTransition.nonneg _
  linarith [mul_nonneg (smoothTransition.nonneg (4*z)) hw]

end Bank
end Detours
