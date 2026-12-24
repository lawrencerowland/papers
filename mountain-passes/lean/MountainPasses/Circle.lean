import MountainPasses.Crossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Criticality at a contact point. A positive directional derivative would give a
uniform family of short rising segments. Their upper ends lie in one positive ball.
This is a direct replacement for the regular coordinate box in §3. -/

noncomputable section
open Set Metric Filter Topology

namespace MountainPasses

variable {f : ℂ → ℝ} {P Q x v : ℂ} {s : ℝ}

private theorem slope (hf : ContDiffOn ℝ 1 f inside) (hx : x ∈ inside)
    (hv : 0 < fderiv ℝ f x v) :
    {z | z ∈ inside ∧ 0 < fderiv ℝ f z v} ∈ 𝓝 x := by
  have hx' := inside_open.mem_nhds hx
  have hc : ContinuousAt (fun z => fderiv ℝ f z v) x :=
    ((hf.continuousOn_fderiv_of_isOpen inside_open le_rfl).continuousAt hx').clm_apply
      continuousAt_const
  exact inter_mem hx' (hc.preimage_mem_nhds (Ioi_mem_nhds hv))

private theorem product_lift {S : Set ℂ} (hS : S ∈ 𝓝 x) (v : ℂ) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 T, y + t • v ∈ S := by
  let g : ℂ × ℝ → ℂ := fun p => p.1 + p.2 • v
  have hg : Continuous g := continuous_fst.add (continuous_snd.smul continuous_const)
  have hgood : g ⁻¹' S ∈ 𝓝 (x, (0:ℝ)) := by
    have h0 : g (x,0) = x := by simp [g]
    exact (hg.tendsto' (x,0) x h0) hS
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hgood
  obtain ⟨U,hU,V,hV,hsub⟩ := hgood
  obtain ⟨T,hT,hTV⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hV)
  refine ⟨T,hT,?_⟩
  filter_upwards [hU] with y hy
  intro t ht
  exact hsub (show (y,t) ∈ U ×ˢ V from ⟨hy, hTV ht⟩)

private theorem rise (hf : ContDiffOn ℝ 1 f inside) (hx : x ∈ inside)
    (hv : 0 < fderiv ℝ f x v) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∀ t ∈ Ioc 0 T,
      y + t • v ∈ inside ∧ f y < f (y + t • v) := by
  obtain ⟨T,hT,hsub⟩ := product_lift (slope hf hx hv) v
  refine ⟨T,hT,?_⟩
  filter_upwards [hsub] with y hl
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun u : ℝ => f (y + u • v)) (fderiv ℝ f (y + t • v) v) t := by
    have h1 := ((hf.differentiableOn le_rfl).differentiableAt
      (inside_open.mem_nhds (hl t ht).1)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => y + u • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    exact h1.comp_hasDerivAt (f := fun u : ℝ => y + u • v) t h2
  have hm : StrictMonoOn (fun u : ℝ => f (y + u • v)) (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact (hl t (interior_subset ht)).2
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  exact ⟨(hl t ht').1, by simpa using hm (left_mem_Icc.mpr hT.le) ht' ht.1⟩

private theorem lift_joined {T : ℝ} (hT : 0 < T) {y : ℂ} (hy : s ≤ f y)
    (hr : ∀ t ∈ Ioc 0 T, y + t • v ∈ inside ∧ f y < f (y + t • v))
    (t : ℝ) (ht : t ∈ Ioc 0 T) :
    JoinedIn (above f s) (y + t • v) (y + T • v) := by
  let g := fun a : ℝ => y + a • v
  have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hpath := ((convex_Ioc (𝕜 := ℝ) 0 T).isPathConnected ⟨t,ht⟩).image hc
  refine (hpath.joinedIn (g t) (mem_image_of_mem g ht) (g T)
    (mem_image_of_mem g (right_mem_Ioc.mpr hT))).mono ?_
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨inside_subset (hr a ha).1, hy.trans_lt (hr a ha).2⟩

theorem contact_critical (hf : ContDiffOn ℝ 1 f inside) (hx : x ∈ inside)
    (hxs : f x = s) (ha : x ∈ closure (upper f s P)) (hb : x ∈ other f s P) :
    fderiv ℝ f x = 0 := by
  by_contra hn
  obtain ⟨v,hv⟩ : ∃ v, 0 < fderiv ℝ f x v := by
    by_contra! hle
    apply hn
    apply ContinuousLinearMap.ext
    intro v
    have hneg := hle (-v)
    rw [map_neg] at hneg
    change fderiv ℝ f x v = 0
    linarith [hle v]
  obtain ⟨T,hT,hr⟩ := rise hf hx hv
  have htop := mem_of_mem_nhds hr T (right_mem_Ioc.mpr hT)
  have hnear : above f s ∈ 𝓝 (x + T • v) := by
    have hi := inside_open.mem_nhds htop.1
    exact inter_mem (mem_of_superset hi inside_subset)
      ((hf.continuousOn.continuousAt hi).preimage_mem_nhds (Ioi_mem_nhds (hxs ▸ htop.2)))
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  have ht : ∀ᶠ y in 𝓝 x, y + T • v ∈ ball (x + T • v) δ :=
    (continuous_id.add (continuous_const (y := T • v))).continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ hδ)
  obtain ⟨z,⟨hzr,hzt⟩,hzu⟩ := mem_closure_iff_nhds.mp ha _ (inter_mem hr ht)
  obtain ⟨y,⟨hyr,hyt⟩,hy,hyn⟩ := mem_closure_iff_nhds.mp hb _ (inter_mem hr ht)
  have hz : JoinedIn (above f s) P (z + T • v) := by
    have hpath := ((convex_Icc (𝕜 := ℝ) 0 T).isPathConnected
      ⟨0, left_mem_Icc.mpr hT.le⟩).image
      (show Continuous (fun t : ℝ => z + t • v) from
        continuous_const.add (continuous_id.smul continuous_const))
    refine JoinedIn.trans hzu ((hpath.joinedIn z ⟨0,left_mem_Icc.mpr hT.le,by simp⟩
      _ ⟨T,right_mem_Icc.mpr hT.le,rfl⟩).mono ?_)
    rintro _ ⟨t,ht',rfl⟩
    rcases ht'.1.eq_or_lt with he | hp
    · simpa [← he] using upper_subset hzu
    have hh := hzr t ⟨hp,ht'.2⟩
    exact ⟨inside_subset hh.1, (upper_subset hzu).2.trans hh.2⟩
  change z + T • v ∈ ball (x + T • v) δ at hzt
  change y + T • v ∈ ball (x + T • v) δ at hyt
  have hbpath := (convex_ball (x + T • v) δ).isPathConnected ⟨_,hzt⟩
  have hyTop := hz.trans ((hbpath.joinedIn _ hzt _ hyt).mono hδsub)
  apply hyn
  have hc : Continuous (fun t : ℝ => y + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  apply mem_closure_of_tendsto ((hc.tendsto' 0 y (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT hT] with t ht'
  exact hyTop.trans (lift_joined hT hy.2 hyr t ht').symm

/-- §3, the circle lemma. No maximizing path and no regularity of the critical set. -/
theorem circle_lemma (hf : ContinuousOn f disc) (hc : ContDiffOn ℝ 1 f inside)
    (h : InteriorPass f P Q s) :
    ∃ x ∈ inside, f x = s ∧ fderiv ℝ f x = 0 ∧
      ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ball x R ⊆ inside ∧
        ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s := by
  obtain ⟨x,hx,hxs,ha,hb,hr⟩ := h.circle_contact hf
  exact ⟨x,hx,hxs,contact_critical hc hx hxs ha hb,hr⟩

end MountainPasses
