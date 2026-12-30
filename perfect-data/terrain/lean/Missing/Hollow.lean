import Missing.Readings

/-! A lone minimum with quadratic growth in one direction. The regular-part
argument adapts Paired.regular_area to a closed subset of the square. -/

noncomputable section

open Filter MeasureTheory Set Topology Metric MountainPasses
open scoped ContDiff Real ENNReal

namespace Missing

open Paired Paired.Sard

variable {f : Plane → ℝ} {s t c R δ : ℝ} {p : Plane} {U : Set Plane}

private theorem regular_part (hU : IsCompact U) (hu : U ⊆ frame) (hf : ContDiff ℝ ∞ f) (hr : ∀ p ∈ U, f p = s → fderiv ℝ f p ≠ 0) :
    BoundedBand f s U := by
  apply hU.induction_on (p := BoundedBand f s)
  · exact ⟨0,le_rfl,by simp [slab]⟩
  · intro A B h hB
    obtain ⟨C,hc,hh⟩ := hB
    refine ⟨C,hc,?_⟩
    filter_upwards [hh] with ε he
    exact (measure_mono (inter_subset_inter_left _ h)).trans he
  · intro A B hA hB
    obtain ⟨C,hc,hh⟩ := hA
    obtain ⟨D,hd,hi⟩ := hB
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [hh,hi,self_mem_nhdsWithin] with ε ha hb he
    change 0 < ε at he
    rw [slab,union_inter_distrib_right,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le _ _).trans (add_le_add ha hb)
  intro p hp
  have hp' : frame ∈ 𝓝[U] p := mem_of_superset self_mem_nhdsWithin hu
  by_cases h : f p = s
  · obtain ⟨b,c,hc,V,hV,ho,ht⟩ := transverse hf (hr p hp h)
    refine ⟨V ∩ frame,inter_mem (mem_nhdsWithin_of_mem_nhds hV) hp',16/c,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact slab_bound hf.continuous (ho.measurableSet.inter measurableSet_Icc)
      inter_subset_right hc b (fun x y z hy hz => ht x y z hy.1 hz.1) _ he
  have hh := half_pos (dist_pos.mpr h)
  refine ⟨{x | dist (f p) s / 2 < dist (f x) s},mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const (hf.continuous.dist continuous_const)).mem_nhds
      (show dist (f p) s / 2 < dist (f p) s by linarith)),0,le_rfl,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hh] with ε he
  have he' : slab f {x | dist (f p) s / 2 < dist (f x) s} s ε = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (show dist (f p) s/2 < dist (f x) s from hx.1).not_ge
      ((mem_ball.mp hx.2).trans he.2).le
  rw [he',measure_empty]
  exact zero_le _


private theorem law_area (hf : Admissible f) {T : Set ℝ} (hm : MeasurableSet T) :
    (Measure.map f ground).real T = volume.real (frame ∩ f ⁻¹' T) := by
  rw [Measure.real_def, Measure.map_apply hf.smooth.continuous.measurable hm,ground,
    square_eq,Measure.restrict_apply' (show MeasurableSet frame from measurableSet_Icc),
    inter_comm]
  rfl

private theorem away (hf : Admissible f)
    (hreg : ∀ q ∈ frame, f q = s → fderiv ℝ f q = 0 → q = p)
    (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      volume.real (slab f (frame \ ball p δ) s t) ≤ K*t := by
  obtain ⟨K,hK,hb⟩ := regular_part (frame_compact.diff (isOpen_ball (x := p) (ε := δ)))
    diff_subset hf.smooth (s := s)
    (fun q hq he hd => hq.2 ((hreg q hq.1 he hd).symm ▸ mem_ball_self hδ))
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht he
  change 0 < t at he
  rw [Measure.real_def]
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ K*t by positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top ht

private theorem lower (hf : Admissible f)
    (hreg : ∀ q ∈ frame, f q = s → fderiv ℝ f q = 0 → q = p)
    (hR : 0 < R) (hc : 0 < c)
    (hmin : ∀ q ∈ ball p R, s + c * (q.2-p.2)^2 ≤ f q) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (Measure.map f ground).real (Ioo (s-t) s) ≤ K*t := by
  obtain ⟨K,_,hb⟩ := away hf hreg hR
  refine ⟨K,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht he
  change 0 < t at he
  rw [law_area hf measurableSet_Ioo]
  refine le_trans (measureReal_mono ?_ (ne_top_of_le_ne_top frame_compact.measure_ne_top
    (measure_mono (inter_subset_left.trans diff_subset)))) ht
  rintro q ⟨hq,hq'⟩
  change f q ∈ Ioo (s-t) s at hq'
  refine ⟨⟨hq,fun hm => ?_⟩,?_⟩
  · exact hq'.2.not_ge ((le_add_of_nonneg_right (by positivity)).trans (hmin q hm))
  change f q ∈ ball s t
  rw [Real.ball_eq_Ioo]
  exact ⟨hq'.1,by linarith [hq'.2]⟩

private theorem upper_estimate (hf : Admissible f) (hR : δ ≤ R) (hδ : 0 < δ)
    (hc : 0 < c) (hmin : ∀ q ∈ ball p R, s + c * (q.2-p.2)^2 ≤ f q)
    (ht : 0 < t) :
    (Measure.map f ground).real (Ico s (s+t)) ≤
      volume.real (slab f (frame \ ball p δ) s t) + 4*δ*(√t / √c) := by
  let S := slab f (frame \ ball p δ) s t
  let T := ball p.1 δ ×ˢ ball p.2 (√t / √c)
  have hT : volume T ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball, Real.volume_ball]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hS : volume S ≠ ⊤ := ne_top_of_le_ne_top frame_compact.measure_ne_top
    (measure_mono (inter_subset_left.trans diff_subset))
  have hsub : frame ∩ f ⁻¹' Ico s (s+t) ⊆ S ∪ T := by
    rintro q ⟨hq,hq'⟩
    change f q ∈ Ico s (s+t) at hq'
    by_cases h : q ∈ ball p δ
    · right
      refine ⟨?_,?_⟩
      · rw [mem_ball,Prod.dist_eq] at h
        exact (max_lt_iff.mp h).1
      have hb := hmin q (ball_subset_ball hR h)
      rw [mem_ball,Real.dist_eq, ← Real.sqrt_div ht.le]
      apply Real.lt_sqrt_of_sq_lt
      rw [sq_abs, lt_div_iff₀ hc]
      nlinarith [hq'.2]
    · left
      refine ⟨⟨hq,h⟩,?_⟩
      change f q ∈ ball s t
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hq'.1],hq'.2⟩
  rw [law_area hf measurableSet_Ico]
  apply (measureReal_mono hsub (measure_union_ne_top hS hT)).trans
  refine (measureReal_union_le _ _).trans ?_
  have harea : volume.real T = 4*δ*(√t / √c) := by
    unfold T
    rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_ball hδ.le,
      Real.volume_real_ball (by positivity)]
    ring
  exact le_of_eq (congrArg _ harea)

private theorem upper (hf : Admissible f)
    (hreg : ∀ q ∈ frame, f q = s → fderiv ℝ f q = 0 → q = p)
    (hR : 0 < R) (hc : 0 < c)
    (hmin : ∀ q ∈ ball p R, s + c * (q.2-p.2)^2 ≤ f q) :
    Tendsto (fun t => (Measure.map f ground).real (Ico s (s+t)) / √t)
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha => Eventually.of_forall (fun t =>
    ha.trans_le (div_nonneg measureReal_nonneg (Real.sqrt_nonneg _))),?_⟩
  intro b hb
  let δ := min R (b*√c/8)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 4*δ/√c ≤ b/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show δ ≤ b*√c/8 from min_le_right _ _]
  obtain ⟨K,_,hk⟩ := away hf hreg hδ
  have ht : Tendsto (fun t : ℝ => K*√t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => K*√t) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  filter_upwards [hk,ht.eventually (gt_mem_nhds (half_pos hb)),self_mem_nhdsWithin]
    with t hu hv he
  change 0 < t at he
  change K*√t < b/2 at hv
  rw [div_lt_iff₀ (by positivity)]
  refine (upper_estimate hf (min_le_left _ _) hδ hc hmin he).trans_lt ?_
  apply (add_le_add hu le_rfl).trans_lt
  calc
    _ = (K*√t + 4*δ/√c)*√t := by
      rw [add_mul,mul_assoc K,Real.mul_self_sqrt he.le]
      ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

theorem hollow_sparse (hf : Admissible f)
    (hreg : ∀ q ∈ frame, f q = s → fderiv ℝ f q = 0 → q = p)
    (hR : 0 < R) (hc : 0 < c)
    (hmin : ∀ q ∈ ball p R, s + c * (q.2-p.2)^2 ≤ f q) :
    sparseAt (Measure.map f ground) s :=
  ⟨lower hf hreg hR hc hmin,upper hf hreg hR hc hmin⟩

/-- A regular level except for one minimum which grows quadratically in
one transverse coordinate can never be the pass on a terrain of this law. -/
theorem hollow_excluded (hf : Admissible f)
    (hreg : ∀ q ∈ frame, f q = s → fderiv ℝ f q = 0 → q = p)
    (hR : 0 < R) (hc : 0 < c)
    (hmin : ∀ q ∈ ball p R, s + c * (q.2-p.2)^2 ≤ f q) :
    s ∉ choices (Measure.map f ground) :=
  excluded (hollow_sparse hf hreg hR hc hmin).1 (hollow_sparse hf hreg hR hc hmin).2

end Missing
