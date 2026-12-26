import Detours.BankSteps

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L : ℝ → ℝ} {N : Plan} {x y z c : ℝ}

def high (N : Plan) (L : ℝ → ℝ) (y : ℝ) := top L y (swing N y)

theorem high_in (hL : Slider L) (N : Plan) (y : ℝ) : high N L y ∈ strip := by
  rcases le_or_gt y (1/32) with h|h
  · have hb := abs_le.mp (top_bound hL N h)
    unfold Descent.amplitude at hb
    exact ⟨by unfold high;linarith [hb.1],by unfold high;linarith [hb.2]⟩
  rw [high,top,swing_zero N (by linarith),mul_zero,add_zero]
  exact ⟨by linarith [smoothTransition.nonneg (2*y-1)],
    by linarith [smoothTransition.le_one (2*y-1)]⟩

theorem high_value (hL : Slider L) (N : Plan) (hy : 0 ≤ y) :
    plain N L (high N L y,y) = level y := by
  rcases le_or_gt (1/32) y with h|h
  · rw [plain_right _ _ _ h]
    have he : high N L y = east 0 y := by
      simp [high,top,swing_zero N (show 1/128 ≤ y by linarith),east]
    rw [he];exact east_top _ hy
  have ht : |high N L y| ≤ 8/5 :=
    (top_bound hL N h.le).trans (by norm_num [Descent.amplitude])
  have hb : broad (swing N y) (high N L y) = 1 := by
    rcases le_or_gt y (1/128) with hu|hu
    · exact on_platform hL (swing_bound N y) hu (by norm_num [high,narrow])
    simp [high,small_top _ _ h.le,swing_zero N hu.le,broad]
  rw [right_eq _ _ _ hy,taper_full ht,one_mul,profile,hb]
  simp [high,narrow,rest,level]

theorem uphill (hL : Slider L) (N : Plan) (hy : y ∈ Ioo (0:ℝ) 1) :
    ¬ IsLocalMaxOn (plain N L) frame (high N L y,y) := by
  intro hm
  let g (z : ℝ) := (high N L z,z)
  have ht : Tendsto g (𝓝[>] y) (𝓝[frame] (high N L y,y)) := by
    have hc : ContinuousAt (high N L) y := by
      have hs := hL.smooth.continuous.continuousAt (x := y)
      have hv := swing_cont N hy.1
      unfold high top;fun_prop (disch := assumption)
    refine tendsto_nhdsWithin_iff.mpr ⟨(hc.prodMk continuousAt_id).continuousWithinAt,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hy.2] with z hz
    exact in_square (high_in hL N z) ⟨by linarith [hy.1,hz.1],by linarith [hz.2]⟩
  have hi : ∀ᶠ z in 𝓝[>] y, z ∈ Ioo y 1 := Ioo_mem_nhdsGT hy.2
  obtain ⟨z,hz,hb⟩ := (hi.and (ht.eventually hm)).exists
  change plain N L (high N L z,z) ≤ plain N L (high N L y,y) at hb
  rw [high_value hL N (hy.1.trans hz.1).le,high_value hL N hy.1.le] at hb
  exact (up_c (Ioo_subset_Icc_self hy) ⟨(hy.1.trans hz.1).le,hz.2.le⟩ hz.1).not_ge hb

theorem only_two (hL : Slider L) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (plain N L) frame (x,y)) : (x,y) = P ∨ (x,y) = Q := by
  by_cases he : y < 0 ∨ 1/32 < y
  · have hh : plain N L =ᶠ[𝓝[frame] (x,y)] raw 0 := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      have ho : IsOpen {p : Plane | p.2 < 0 ∨ 1/32 < p.2} :=
        (isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd)
      filter_upwards [ho.mem_nhds (x := (x,y)) he] with p hp
      rcases hp with h|h
      · exact plain_left N L _ h.le
      exact plain_right N L _ h.le
    exact peaks hz (hm.congr hh hz)
  push Not at he
  have hy : y ∈ Ioc (0:ℝ) (1/32) := ⟨he.1.lt_of_ne (off_zero hL hz hm).symm,he.2⟩
  have ht : x = high N L y := on_crown hL hz hm hy (must_reach_crown hL hz hm hy)
  rw [ht] at hm
  exact (uphill hL N ⟨hy.1,by linarith [hy.2]⟩ hm).elim

theorem ok_plain (hn : Slow (frequency N)) (hL : Slider L) :
    Admissible (plain N L) := by
  have hl : plain N L P = 800 := (plain_left _ _ _ (by norm_num : (-1:ℝ) ≤ 0)).trans (left_top 0)
  have hr : plain N L Q = 800 := (plain_right _ _ _ (by norm_num : 1/32 ≤ (1:ℝ))).trans (right_top 0)
  refine ⟨smooth_plain hn hL,fun p => plain_rim hL N,fun p => plain_pos N L,hl,hr,?_⟩
  rintro ⟨x,y⟩ hz
  refine ⟨only_two hL hz,fun h => ?_⟩
  have he : plain N L (x,y) = 800 := h.elim (fun e => by rw [e]; exact hl)
    (fun e => by rw [e]; exact hr)
  apply IsMaxOn.localize
  rintro ⟨v,z⟩ hv
  exact (plain_max N L v ⟨hv.1.2,hv.2.2⟩).trans
    ((ceiling ⟨hv.1.2,hv.2.2⟩).trans_eq he.symm)

theorem ok_hill (hn : Slow (frequency N)) (hL : Slider L) :
    Admissible (mapHill N L) :=
  wrap.admissible (across.admissible (ok_plain hn hL))

end Bank
end Detours
