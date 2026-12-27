import Climb.Slopes
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y u a b : ℝ} {i : Bool}

theorem on_frame (hx : x ∈ strip) (hy : y ∈ strip) : (x,y) ∈ frame :=
  square_eq ▸ (show (x,y) ∈ strip ×ˢ strip from ⟨hx,hy⟩)

theorem rim (i : Bool) {p : Plane} (hp : p ∈ frame) (he : p ∉ Sard.inner) :
    hill i p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  change (x ∈ strip ∧ y ∈ strip) at hp
  by_cases h : x = -2 ∨ x = 2
  · simp only [hill,edge_zero h,zero_mul]
  have hx : x ∈ Ioo (-2:ℝ) 2 := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm (not_or.mp h).1),
    lt_of_le_of_ne hp.1.2 (not_or.mp h).2⟩
  rcases hp.2.1.eq_or_lt with h|h
  · simp only [hill,← h,at0L,mul_zero]
  rcases hp.2.2.eq_or_lt with k|k
  · simp only [hill,k,at7R,mul_zero]
  exact (he ⟨hx,h,k⟩).elim

theorem pos (i : Bool) {p : Plane} (hp : p ∈ Sard.inner) : 0 < hill i p :=
  mul_pos (edge_pos hp.1) (raw_inside i (Ioo_subset_Icc_self hp.1) hp.2).1

theorem ceiling (i : Bool) {p : Plane} (hp : p ∈ frame) : hill i p ≤ 800 := by
  by_cases he : p ∈ Sard.inner
  · have h := raw_inside i (Ioo_subset_Icc_self he.1) he.2
    exact (mul_le_of_le_one_left h.1.le (edge_le _)).trans h.2
  rw [rim i hp he]
  norm_num

theorem interior (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (hill i) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [rim i hz hn] at hb
  exact (pos i ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem local_bound (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (hill i) frame (x,y)) :
    ∀ᶠ p in 𝓝 (x,y), hill i p ≤ hill i (x,y) := by
  have h : ∀ᶠ p in 𝓝[frame] (x,y), hill i p ≤ hill i (x,y) := hm
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (inner_open.mem_nhds hz) inner_sub)] at h
  exact h

theorem max_column (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (hill i) frame (x,y)) :
    IsLocalMax (raw i x) y := by
  have hc : Tendsto (fun t : ℝ => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
    (show Continuous (fun t : ℝ => (x,t)) by fun_prop).continuousAt
  exact (hc.eventually (local_bound hz hm)).mono
    (fun _ ht => le_of_mul_le_mul_left ht (edge_pos hz.1))

theorem no_up {f : ℝ → ℝ} (hm : IsLocalMax f y) (hu : StrictMonoOn f (Icc a b))
    (h : a ≤ y) (k : y < b) : False := by
  have hf : ∀ᶠ s in 𝓝[>] y, f s ≤ f y := (show ∀ᶠ s in 𝓝 y, f s ≤ f y from hm).filter_mono
    nhdsWithin_le_nhds
  obtain ⟨s,hs,hc⟩ := ((show ∀ᶠ s in 𝓝[>] y, s ∈ Ioo y b from Ioo_mem_nhdsGT k).and hf).exists
  exact (hu ⟨h,k.le⟩ ⟨h.trans hs.1.le,hs.2.le⟩ hs.1).not_ge hc

theorem no_down {f : ℝ → ℝ} (hm : IsLocalMax f y) (hu : StrictAntiOn f (Icc a b))
    (h : a < y) (k : y ≤ b) : False := by
  have hf : ∀ᶠ s in 𝓝[<] y, f s ≤ f y := (show ∀ᶠ s in 𝓝 y, f s ≤ f y from hm).filter_mono
    nhdsWithin_le_nhds
  obtain ⟨s,hs,hc⟩ := ((show ∀ᶠ s in 𝓝[<] y, s ∈ Ioo a y from Ioo_mem_nhdsLT h).and hf).exists
  exact (hu ⟨hs.1.le,hs.2.le.trans k⟩ ⟨h.le,k⟩ hs.2).not_ge hc

theorem edge_toward (x : ℝ) (hu : |u| ≤ 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    edge x ≤ edge ((1-t)*x+t*u) := by
  have h {s a : ℝ} (ha : -1 ≤ a) :
      ramp (-2) (-1.6) s ≤ ramp (-2) (-1.6) ((1-t)*s+t*a) := by
    rcases le_total s a with h|h
    · exact ramp_mono (by norm_num) (by nlinarith [ht.1])
    rw [after (by norm_num) (show -1.6 ≤ (1-t)*s+t*a by nlinarith [ht.2])]
    exact ramp_le ..
  rw [abs_le] at hu
  unfold edge
  rw [show -((1-t)*x+t*u) = (1-t)*(-x)+t*(-u) by ring]
  exact mul_le_mul (h hu.1) (h (by linarith [hu.2])) (ramp_nn ..) (ramp_nn ..)

theorem summit (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (hill i) frame (x,y))
    (hu : |u| ≤ 1) (hk : ∀ t, raw i t y = top u t) : x = u := by
  by_contra hn
  have hx : x ∈ strip := Ioo_subset_Icc_self hz.1
  have hu' : u ∈ strip := ⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x+t*u,y))
    (by fun_prop) (by simp) (fun _ h => on_frame (blend_mem hx hu' h) (Ioo_subset_Icc_self hz.2))
  simp only [hill,hk] at hb
  have hq : ((1-t)*x+t*u-u)^2 < (x-u)^2 := by
    rw [show (1-t)*x+t*u-u = (1-t)*(x-u) by ring,mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by nlinarith [ht.1,ht.2])
  have hh : top u x < top u ((1-t)*x+t*u) := by unfold top; linarith
  exact hb.not_gt ((mul_lt_mul_of_pos_left hh (edge_pos hz.1)).trans_le
    (mul_le_mul_of_nonneg_right (edge_toward x hu ht) (by linarith [(high hx hu).1])))

end Climb
