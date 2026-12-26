import Water.Narrow

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

/-! The row taper cannot introduce a new critical height. The slope
argument below follows Paired.Crest.critical_spine, using the additional
monotonicity of rowHeight on every segment to the crest. -/

variable {S : Set ℝ} (B : Layout S) (s : S) {x y : ℝ}

theorem critical_axis (hi : (x,y) ∈ Paired.Sard.inner)
    (hg : fderiv ℝ (narrow B s) (x,y) = 0) : x = track y := by
  by_contra hn
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hy : y ∈ strip := Ioo_subset_Icc_self hi.2
  let v := track y
  let w := fun t : ℝ => ((1-t)*x+t*v,y)
  have hw : DifferentiableAt ℝ w 0 := by unfold w;fun_prop
  have ht : HasDerivAt (narrow B s ∘ w) 0 0 := by
    have hh := (((narrow_smooth B s).differentiable (by simp)) (w 0)).hasFDerivAt.comp_hasDerivAt
      0 hw.hasDerivAt
    rw [show w 0 = (x,y) by simp [w],hg,ContinuousLinearMap.zero_apply] at hh
    exact hh
  let L := rowHeight B s x y
  have ha : 0 < L := (row_bounds B s x y).2 ((B.crest s).positive hi.2)
  have hk := B.curv.1
  have hp : 0 < taper x := smoothTransition.pos_of_pos (by
    have hx' : x ∈ Ioo (-2:ℝ) 2 := hi.1
    nlinarith [hx'.1,hx'.2])
  let D := taper x * L * B.k * (x-v)^2
  have hb : 0 < D := mul_pos (mul_pos (mul_pos hp ha) hk)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  obtain ⟨t,ht',hlo⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (ht.tendsto_slope_zero_right.eventually (gt_mem_nhds hb))).exists
  rw [zero_add,smul_eq_mul,inv_mul_lt_iff₀ ht'.1,sub_lt_iff_lt_add] at hlo
  apply hlo.not_ge
  let z := (1-t)*x+t*v
  have hq : 0 ≤ 1-B.k*(z-v)^2 := by
    have hr : 71/80 ≤ 1-B.k*(z-v)^2 :=
      (B.crest s).factor (blend_mem hx ((B.crest s).p_in hy) ht') hy
    linarith
  have hi1 := mul_le_mul_of_nonneg_right (taper_towards x (track_abs y) ht')
    (mul_nonneg ha.le hq)
  have hi2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (row_towards B s x y ht') hq)
    (show 0 ≤ taper z from smoothTransition.nonneg _)
  have h1 : t*D + taper x*(L*(1-B.k*(x-v)^2)) ≤ taper x*(L*(1-B.k*(z-v)^2)) := by
    have hl := mul_nonneg (show 0 ≤ t*(1-t) by nlinarith [ht'.1,ht'.2]) hb.le
    unfold D z at *
    linarith
  simp only [Function.comp_apply,w,zero_mul,sub_zero,one_mul,add_zero,narrow,filled]
  exact h1.trans (hi1.trans hi2)

theorem critical_row (hi : (x,y) ∈ Paired.Sard.inner)
    (hg : fderiv ℝ (narrow B s) (x,y) = 0) :
    narrow B s (x,y) = B.R s y ∧ deriv (B.R s) y = 0 := by
  have he := critical_axis B s hi hg
  subst x
  let w := fun t => (track t,t)
  have hw := (track_smooth.differentiable (by simp) y).prodMk (differentiableAt_id (𝕜 := ℝ))
  have hh := ((narrow_smooth B s).differentiable (by simp) (w y)).hasFDerivAt.comp_hasDerivAt
    y hw.hasDerivAt
  rw [show w y = (track y,y) from rfl,hg,ContinuousLinearMap.zero_apply] at hh
  refine ⟨narrow_crest B s (Ioo_subset_Icc_self hi.2),HasDerivAt.deriv (hh.congr_of_eventuallyEq ?_)⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ Ioo (-2:ℝ) 2 from hi.2)] with t ht
  exact (narrow_crest B s (Ioo_subset_Icc_self ht)).symm

theorem narrow_left : narrow B s (-1,-1) = 800 := by
  simpa [track_left] using (narrow_crest B s (y := -1)
    (by norm_num [strip])).trans (end_at (B.part_near s) (by norm_num))

theorem narrow_right : narrow B s (1,1) = 800 := by
  simpa [track_right] using (narrow_crest B s (y := 1)
    (by norm_num [strip])).trans (B.top_level s)

theorem max_inside (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (narrow B s) frame (x,y)) :
    (x,y) ∈ Paired.Sard.inner := by
  have hx : x ∈ strip := ⟨hz.1.1,hz.2.1⟩
  have hy : y ∈ strip := ⟨hz.1.2,hz.2.2⟩
  have hmove {u t : ℝ} (hu : u ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*u ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2.le),ht.1]
  by_contra hn
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove hx hu,hmove hy hu⟩)
  rw [narrow_rim B s hz hn] at hb
  exact (positive B s ⟨hmove hx ht,hmove hy ht⟩).not_ge hb

theorem narrow_peaks (hz : (x,y) ∈ frame) :
    IsLocalMaxOn (narrow B s) frame (x,y) ↔ (x,y) = (-1,-1) ∨ (x,y) = (1,1) := by
  have hy : y ∈ strip := ⟨hz.1.2,hz.2.2⟩
  constructor
  · intro hm
    have hi := max_inside B s hz hm
    have hsp := critical_axis B s hi (hm.isLocalMax
      (mem_of_superset (inner_open.mem_nhds hi) inner_sub)).fderiv_eq_zero
    subst x
    let P : Plane → Plane := fun z => (track z.2,z.2)
    have ht : Tendsto P (𝓝[frame] (track y,y)) (𝓝[frame] (track y,y)) := by
      have hc : Continuous P := (track_smooth.continuous.comp continuous_snd).prodMk continuous_snd
      apply (hc.continuousWithinAt (s := frame) (x := (track y,y))).tendsto_nhdsWithin
      intro p hp
      rw [← square_eq] at hp ⊢
      exact ⟨(B.crest s).p_in hp.2,hp.2⟩
    apply ((B.admissible s).maxima _ hz).mp
    change ∀ᶠ z in 𝓝[frame] (track y,y), narrow B s z ≤ narrow B s (track y,y) at hm
    change ∀ᶠ z in 𝓝[frame] (track y,y), B.terrain s z ≤ B.terrain s (track y,y)
    filter_upwards [ht.eventually hm,self_mem_nhdsWithin] with z h h'
    rw [← square_eq] at h'
    change narrow B s (track z.2,z.2) ≤ _ at h
    rw [narrow_crest B s h'.2,narrow_crest B s hy] at h
    exact (((B.crest s).below h'.1 h'.2).trans h).trans_eq ((B.crest s).on_crest hy).symm
  intro hh
  have he : narrow B s (x,y) = 800 := by
    rcases hh with h|h
    · rw [h,narrow_left]
    rw [h,narrow_right]
  apply IsMaxOn.localize
  intro z h
  rw [he]
  rw [← square_eq] at h
  exact (ceiling B s h.1 h.2).trans ((B.crest s).ceiling h.2)

theorem narrow_ok : Admissible (narrow B s) :=
  ⟨narrow_smooth B s,fun _ => narrow_rim B s,fun _ => positive B s,narrow_left B s,
    narrow_right B s,fun _ => narrow_peaks B s⟩

end Water.Wrap
