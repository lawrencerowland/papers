import Paired.CrestWalk
/-! Fixed laws and connected families. In the converse, equality
of column laws implies both the joint law and equality of outlines. -/
noncomputable section
open MeasureTheory Set Metric Filter Topology TwoSummits
namespace Paired
open Sard
variable {f g : Plane → ℝ} {δ : ℝ}

theorem compare_pass (hf : Admissible f) (h : ∀ z ∈ frame, f z - g z ≤ δ) :
    bestPass f ≤ bestPass g + δ := by
  apply csSup_le (floors_nonempty hf)
  rintro r ⟨X,Y,hw,hr⟩
  apply sub_le_iff_le_add.mp
  refine le_csSup (floors_bdd g) ⟨X,Y,hw,?_⟩
  intro t ht
  linarith [h _ (walk_in hw ht),hr t ht]

theorem stable (hf : Admissible f) (hg : Admissible g)
    (h : ∀ z ∈ frame, |f z - g z| ≤ δ) : |bestPass f - bestPass g| ≤ δ := by
  rw [abs_le]
  constructor
  · linarith [compare_pass hg (g := f) (δ := δ) (fun z hz => by linarith [(abs_le.mp (h z hz)).1])]
  linarith [compare_pass hf (g := g) (fun z hz => (abs_le.mp (h z hz)).2)]

theorem no_interval (μ : Measure ℝ) {a b : ℝ} (hh : Icc a b ⊆ choices μ) : b ≤ a := by
  have h := measure_mono (μ := volume) hh
  rw [Real.volume_Icc,box_null (choices_box μ),nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero,sub_nonpos] at h
  exact h

theorem fixed_family {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (μ : Measure ℝ) (F : T → Plane → ℝ)
    (hf : ∀ t, Admissible (F t)) (hl : ∀ t, Measure.map (F t) ground = μ)
    (hc : ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 t, ∀ p ∈ frame, |F u p - F t p| ≤ ε)
    (a b : T) : bestPass (F a) = bestPass (F b) := by
  let H := fun t => bestPass (F t)
  have h : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hc t _ (half_pos hε)] with u hu
    rw [Real.dist_eq]
    exact (stable (hf u) (hf t) hu).trans_lt (half_lt_self hε)
  have hi : range H ⊆ choices μ := by
    rintro _ ⟨t,rfl⟩
    exact ⟨F t,hf t,hl t,rfl⟩
  have hh := (isPreconnected_range h).ordConnected
  exact le_antisymm (no_interval μ ((hh.out (mem_range_self b) (mem_range_self a)).trans hi))
    (no_interval μ ((hh.out (mem_range_self a) (mem_range_self b)).trans hi))

def column (f : Plane → ℝ) (x y : ℝ) := f (x,y)

def Columns (f g : Plane → ℝ) : Prop :=
  ∀ x ∈ strip, ∀ s : Set ℝ, MeasurableSet s →
    mass (column f x) s (-2) 2 = mass (column g x) s (-2) 2

def Outlines (f g : Plane → ℝ) : Prop :=
  ∀ x ∈ strip, ∃ h, IsGreatest (column f x '' strip) h ∧ IsGreatest (column g x '' strip) h

theorem col_cont (hf : Continuous f) (x : ℝ) : Continuous (column f x) :=
  hf.comp (continuous_const.prodMk continuous_id)

theorem Columns.symm (h : Columns f g) : Columns g f :=
  fun x hx s hs => (h x hx s hs).symm

theorem Columns.trans {v : Plane → ℝ} (h : Columns f g) (h' : Columns g v) : Columns f v :=
  fun x hx s hs => (h x hx s hs).trans (h' x hx s hs)

theorem column_top (hf : Admissible f) (h : Columns f g) {x : ℝ} (hx : x ∈ strip)
    {a : ℝ} (ha : IsGreatest (column g x '' strip) a) (hg : Admissible g) :
    ∀ y ∈ strip, column f x y ≤ a := by
  intro y hy
  by_contra! hh
  have ha' : 0 ≤ a := by
    have h₀ := ha.2 (mem_image_of_mem (column g x) (by norm_num [strip] : (-2:ℝ) ∈ strip))
    exact (hg.rim (x,-2) (by rw [← square_eq];exact ⟨hx,by norm_num [strip]⟩)
      (fun h => (lt_irrefl _ h.2.1))).symm.le.trans h₀
  have hi : (x,y) ∈ Sard.inner := by
    by_contra hn
    exact hh.not_ge ((hf.rim (x,y) (by rw [← square_eq];exact ⟨hx,hy⟩) hn).le.trans ha')
  have ht := h x hx (Ioi a) measurableSet_Ioi
  have he : Icc (-2) 2 ∩ column g x ⁻¹' Ioi a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (ha.2 (mem_image_of_mem _ hz.1)).not_gt hz.2
  unfold mass at ht
  rw [he,measure_empty] at ht
  have hu := (isOpen_Ioo (a := (-2:ℝ)) (b := 2)).inter ((isOpen_Ioi (a := a)).preimage (col_cont hf.smooth.continuous x))
  exact (hu.measure_pos volume ⟨y,hi.2,hh⟩).not_ge
    ((measure_mono (inter_subset_inter Ioo_subset_Icc_self (Subset.refl _))).trans_eq ht)

theorem Columns.outlines (h : Columns f g) (hf : Admissible f) (hg : Admissible g) :
    Outlines f g := by
  intro x hx
  have hs : strip.Nonempty := ⟨0,by norm_num [strip]⟩
  obtain ⟨a,ha⟩ := (isCompact_Icc.image (col_cont hf.smooth.continuous x)).exists_isGreatest
    (hs.image _)
  obtain ⟨b,hb⟩ := (isCompact_Icc.image (col_cont hg.smooth.continuous x)).exists_isGreatest
    (hs.image _)
  have he : a = b := by
    obtain ⟨u,hu,he⟩ := ha.1
    obtain ⟨v,hv,he'⟩ := hb.1
    exact le_antisymm (he ▸ column_top hf h hx hb hg u hu)
      (he' ▸ column_top hg h.symm hx ha hf v hv)
  exact ⟨a,ha,he.symm ▸ hb⟩

def joint (f : Plane → ℝ) (p : Plane) := (p.1, f p)

theorem Columns.joint_law (h : Columns f g) (hf : Continuous f) (hg : Continuous g) :
    Measure.map (joint f) ground = Measure.map (joint g) ground := by
  have sq : MeasurableSet (strip ×ˢ strip) := measurableSet_Icc.prod measurableSet_Icc
  ext s hs
  have hm {u : Plane → ℝ} (hu : Continuous u) : Measurable (joint u) :=
    measurable_fst.prodMk hu.measurable
  have he {u : Plane → ℝ} (hu : Continuous u) := hm hu hs
  unfold ground
  rw [Measure.map_apply (hm hf) hs,Measure.map_apply (hm hg) hs,
    Measure.restrict_apply (he hf),Measure.restrict_apply (he hg),
    Measure.volume_eq_prod,Measure.prod_apply ((he hf).inter sq),
    Measure.prod_apply ((he hg).inter sq)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ strip
  · have heq (u : Plane → ℝ) :
        Prod.mk x ⁻¹' (joint u ⁻¹' s ∩ strip ×ˢ strip) =
        strip ∩ column u x ⁻¹' (Prod.mk x ⁻¹' s) := by
      ext y
      simp [joint,column,hx,and_comm]
    rw [heq,heq]
    exact h x hx _ ((measurable_const.prodMk measurable_id) hs)
  · have hn (u : Plane → ℝ) : Prod.mk x ⁻¹' (joint u ⁻¹' s ∩ strip ×ˢ strip) = ∅ := by
      ext y
      simp [hx]
    rw [hn,hn]

theorem Columns.law (h : Columns f g) (hf : Continuous f) (hg : Continuous g) :
    Measure.map f ground = Measure.map g ground := by
  have he := congrArg (Measure.map (Prod.snd : Plane → ℝ)) (h.joint_law hf hg)
  unfold joint at he
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hf.measurable),
    Measure.map_map measurable_snd (measurable_fst.prodMk hg.measurable)] at he
  exact he
end Paired
