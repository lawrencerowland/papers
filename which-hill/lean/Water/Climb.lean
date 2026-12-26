import Water.Effort

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

/-! A dominated function cannot decrease along an ascending line.
At any noncritical point we can ascend on such a line. -/

variable {Ω : Set ℂ} {f u : ℂ → ℝ} {x y v : ℂ} {a b t : ℝ}

theorem positive_vector (hn : fderiv ℝ f x ≠ 0) : ∃ v, 0 < fderiv ℝ f x v := by
  by_contra! hle
  apply hn
  apply ContinuousLinearMap.ext
  intro w
  have hh := hle (-w)
  rw [map_neg] at hh
  change fderiv ℝ f x w = 0
  linarith [hle w]

theorem ray_deriv (hf : Region Ω f) (h : ray x v t ∈ Ω) :
    HasDerivAt (fun s => f (ray x v s)) (fderiv ℝ f (ray x v t) v) t := by
  have hh : HasDerivAt (ray x v) v t := by
    simpa only [ray,one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (hf.diff h).hasFDerivAt.comp_hasDerivAt (f := ray x v) t hh

theorem uphill (hf : Region Ω f) (hx : x ∈ Ω) (hn : fderiv ℝ f x ≠ 0) :
    ∃ y, segment ℝ x y ⊆ Ω ∧ f x < f y ∧
      StrictMonoOn (fun t => f (ray x (y-x) t)) unit := by
  obtain ⟨v,hv⟩ := positive_vector hn
  have hc : Continuous (ray x v) := by unfold ray;fun_prop
  have ht := hc.tendsto' 0 x (by simp [ray])
  have hh : ContinuousAt (fun z => fderiv ℝ f z v) x :=
    ((hf.smooth.continuousOn_fderiv_of_isOpen hf.opened le_rfl).continuousAt
      (hf.opened.mem_nhds hx)).clm_apply continuousAt_const
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ray x v t ∈ Ω ∧ 0 < fderiv ℝ f (ray x v t) v :=
    ht.eventually ((eventually_mem_set.mpr (hf.opened.mem_nhds hx)).and
      (hh.eventually (lt_mem_nhds hv)))
  obtain ⟨T,hT,hgood⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds he)
  have hm : StrictMonoOn (fun s => f (ray x v s)) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun t h => (ray_deriv hf (hgood h).1).continuousAt.continuousWithinAt)
    intro t h
    have ha := hgood (interior_subset h)
    rw [(ray_deriv hf ha.1).deriv]
    exact ha.2
  have scaled (s : ℝ) : ray x (ray x v T-x) s = ray x v (s*T) := by
    rw [ray,ray,ray,add_sub_cancel_left,smul_smul]
  have hu (s : ℝ) (hs : s ∈ unit) : s*T ∈ Icc 0 T :=
    ⟨mul_nonneg hs.1 hT.le,mul_le_of_le_one_left hT.le hs.2⟩
  refine ⟨ray x v T,?_,?_,?_⟩
  · rw [segment_eq_image']
    rintro _ ⟨s,hs,rfl⟩
    change ray x (ray x v T-x) s ∈ Ω
    rw [scaled]
    exact (hgood (hu s hs)).1
  · simpa [ray] using hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  intro s hs t h hst
  simp only [scaled]
  exact hm (hu s hs) (hu t h) (mul_lt_mul_of_pos_right hst hT)

theorem ray_front (h : segment ℝ x y ⊆ Ω)
    (hm : MonotoneOn (fun t => f (ray x (y-x) t)) unit)
    (hu : Dominated Ω f u) {z : ℂ} (hz : z ∈ segment ℝ x y) :
    f x ≤ f z ∧ u x ≤ u z := by
  rw [segment_eq_image'] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  let q := ray x (y-x) t
  have hs : segment ℝ x q ⊆ Ω :=
    ((convex_segment (𝕜 := ℝ) x y).segment_subset (left_mem_segment ..) (ray_mem x y ht)).trans h
  have hel (s : ℝ) : ray x (q-x) s = ray x (y-x) (s*t) := by
    rw [ray,show q=x+t • (y-x) by rfl,add_sub_cancel_left,smul_smul];rfl
  have hx (s : ℝ) (hs : s ∈ unit) : s*t ∈ unit :=
    ⟨mul_nonneg hs.1 ht.1,mul_le_one₀ hs.2 ht.1 ht.2⟩
  have hc : MonotoneOn (fun s => f (ray x (q-x) s)) unit := by
    intro a ha b hb hab
    simp only [hel]
    exact hm (hx a ha) (hx b hb) (mul_le_mul_of_nonneg_right hab ht.1)
  refine ⟨?_,?_⟩
  · simpa [ray] using hm begin_mem ht ht.1
  exact (hu (rising hs hc)).trans_eq (zero_add _)

end Water.Down
