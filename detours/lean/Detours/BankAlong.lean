import Detours.BankSummit

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L : ℝ → ℝ} {N : Plan} {x y z K c t : ℝ}

theorem closer (hn : x ≠ z) (ht : t ∈ Ioo (0:ℝ) 1) :
    ((1-t)*x+t*z-z)^2 < (x-z)^2 := by
  rw [show (1-t)*x+t*z-z = (1-t)*(x-z) by ring,mul_pow]
  exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    (by nlinarith [ht.1,ht.2])

theorem closer_broad (h : broad c x ≠ 0) (hb : broad c x ≠ 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    broad c x < broad c ((1-t)*x+t*c) := by
  have he : 0 < 64*(1-256*(x-c)^2) := lt_of_not_ge fun hm =>
    h (smoothTransition.zero_of_nonpos hm)
  have hu : 64*(1-256*(x-c)^2) < 1 := lt_of_not_ge fun hm =>
    hb (smoothTransition.one_of_one_le hm)
  have hn : x ≠ c := fun hh => hb (broad_one (by rw [hh];norm_num))
  have hv := closer hn ht
  rcases le_or_gt 1 (64*(1-256*((1-t)*x+t*c-c)^2)) with h'|h'
  · rw [show broad c ((1-t)*x+t*c) = 1 from smoothTransition.one_of_one_le h']
    exact lt_of_le_of_ne (smoothTransition.le_one _) hb
  exact step_strict ⟨he.le,hu.le⟩ ⟨by linarith,h'.le⟩ (by linarith)

theorem closer_narrow (hk : 256 ≤ K) (h : narrow K z x ≠ 0)
    (hn : x ≠ z) (ht : t ∈ Ioo (0:ℝ) 1) :
    narrow K z x < narrow K z ((1-t)*x+t*z) := by
  have he : 0 < 1-K*(x-z)^2 := lt_of_not_ge fun hm =>
    h (smoothTransition.zero_of_nonpos hm)
  have hv := mul_lt_mul_of_pos_left (closer hn ht) (show 0 < K by linarith)
  have hb (u : ℝ) : 1-K*u^2 ≤ 1 := sub_le_self _ (mul_nonneg (by linarith) (sq_nonneg _))
  exact step_strict ⟨he.le,hb _⟩ ⟨by linarith,hb _⟩ (by linarith)

theorem inward (hL : Slider L) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (plain N L) frame (x,y)) (hy : y ∈ Ioc (0:ℝ) (1/32))
    (hc : |c| ≤ Descent.amplitude) :
    ∃ t ∈ Ioo (0:ℝ) 1,
      profile L y (swing N y) ((1-t)*x+t*c) ≤ profile L y (swing N y) x := by
  have hx := profile_in hL hy.2 (nonempty_profile hL hz hm hy)
  have hf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : |(1-t)*x+t*c| ≤ 8/5 := by
    have h1 := (abs_add_le ((1-t)*x) (t*c))
    rw [abs_mul,abs_mul,abs_of_pos ht.1,abs_of_pos (sub_pos.mpr ht.2)] at h1
    unfold Descent.amplitude at hc
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hc ht.1.le, ht.1,ht.2]
  have hg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-t)*x+t*c ∈ strip := by
    have hh := abs_le.mp (hf _ ht)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x+t*c,y)) (by fun_prop) (by simp)
    (fun _ ht => in_square (hg _ ht) ⟨hz.1.2,hz.2.2⟩)
  rw [right_eq _ _ _ hy.1.le,right_eq _ _ _ hy.1.le,taper_full (hf _ ht),
    taper_full (by linarith : |x| ≤ 8/5),one_mul,one_mul] at hb
  exact ⟨t,ht,le_of_add_le_add_left hb⟩

theorem on_crown (hL : Slider L) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (plain N L) frame (x,y)) (hy : y ∈ Ioc (0:ℝ) (1/32))
    (h : crown N L y x ≠ 0) : x = top L y (swing N y) := by
  by_contra hn
  obtain ⟨t,ht,hb⟩ := inward hL hz hm hy (top_bound hL N hy.2)
  have hh := closer_narrow (wmin y (swing N y)) h hn ht
  have hu : broad (swing N y) x ≤ broad (swing N y) ((1-t)*x+t*top L y (swing N y)) := by
    rcases le_or_gt y (1/128) with he|he
    · have h0 : 0 ≤ crown N L y x := smoothTransition.nonneg _
      rw [(lifted hL he h).1,(lifted hL he (h0.trans_lt hh).ne').1]
    have hv : top L y (swing N y) = swing N y := by
      rw [small_top _ _ hy.2,swing_zero N he.le,mul_zero]
    rw [hv]
    apply smoothTransition.monotone
    linarith [closer (show x ≠ swing N y from hv ▸ hn) ht]
  exact hb.not_gt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu (base_nn y))
    (mul_lt_mul_of_pos_left hh (rest_gt hy)))

end Bank
end Detours
