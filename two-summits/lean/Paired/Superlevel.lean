import Paired.Restore
/-! An elementary alternative to the primitive argument in §9.
Above any given level the entire open superlevel set in a column
is translated, even when it has many components. -/
noncomputable section
open Set Real MeasureTheory TwoSummits
open scoped ENNReal
namespace Paired.Third

theorem shift_above {f δ : ℝ → ℝ} (hf : Continuous f) (hd : Monotone δ)
    (hm : StrictMono (fun t => t + δ (f t))) (y h : ℝ) :
    h < f y ↔ h < f (y+δ (f y)-δ h) := by
  let v := y+δ (f y)-δ h
  constructor
  · intro hh
    by_contra! hn
    have hv : y ≤ v := by unfold v;linarith [hd hh.le]
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hv hf.continuousOn
      (show h ∈ Icc (f v) (f y) from ⟨hn,hh.le⟩)
    have hu' := hu.1.lt_of_ne (by rintro rfl;exact hh.ne he.symm)
    have hb : y+δ (f y) < u+δ (f u) := hm hu'
    rw [he] at hb
    unfold v at *
    linarith [hu.2]
  intro hh
  by_contra! hn
  have hv : v ≤ y := by unfold v;linarith [hd hn]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hv hf.continuousOn
    (show h ∈ Icc (f y) (f v) from ⟨hn,hh.le⟩)
  have hh' : h < f v := hh
  have hu' := hu.1.lt_of_ne (fun he' => hh'.ne (he.symm.trans (congrArg f he'.symm)))
  have hb : u+δ (f u) ≤ y+δ (f y) := hm.monotone hu.2
  rw [he] at hb
  unfold v at *
  linarith

theorem translated (x y h : ℝ) :
    h < third (x,y) ↔ h < raw.hill (x,y+ -change x h) := by
  obtain ⟨u,rfl⟩ := Y_onto x y
  rw [third_at]
  exact shift_above (col_cont raw.smooth.continuous x) (change_mono x) (Y_mono x) u h

theorem within_original (x y : ℝ) {h : ℝ} (hh : 0 ≤ h) (hy : h < raw.hill (x,y)) :
    y ∈ strip := by
  by_contra hn
  rw [raw_zero x (by by_contra! hl; exact hn ⟨hl.1.le,hl.2.le⟩)] at hy
  exact hh.not_gt hy

theorem within_final (x y : ℝ) {h : ℝ} (hh : 0 ≤ h) (hy : h < third (x,y)) :
    y ∈ strip := by
  obtain ⟨u,rfl⟩ := Y_onto x y
  rw [third_at] at hy
  exact (strip_iff x u).mpr (within_original x u hh hy)

theorem above_length {x : ℝ} (hx : x ∈ strip) (h : ℝ) :
    mass (column third x) (Ioi h) (-2) 2 = mass (column raw.hill x) (Ioi h) (-2) 2 := by
  by_cases hh : 0 ≤ h
  · have he : Icc (-2) 2 ∩ (column third x) ⁻¹' Ioi h =
        (fun y => y+ -change x h) ⁻¹' (Icc (-2) 2 ∩ (column raw.hill x) ⁻¹' Ioi h) := by
      ext y
      constructor
      · intro hy
        have ht := (translated x y h).mp hy.2
        exact ⟨within_original _ _ hh ht,ht⟩
      intro hy
      have ht := (translated x y h).mpr hy.2
      exact ⟨within_final _ _ hh ht,ht⟩
    rw [mass,he,measure_preimage_add_right]
    rfl
  have ho (y : ℝ) (hy : y ∈ strip) : 0 ≤ raw.hill (x,y) := by
    by_cases hi : (x,y) ∈ Sard.inner
    · exact (raw.interior hi).le
    exact (raw.edge (by rw [← square_eq];exact ⟨hx,hy⟩) hi).ge
  have hf (y : ℝ) (hy : y ∈ strip) : 0 ≤ third (x,y) := by
    obtain ⟨u,rfl⟩ := Y_onto x y
    rw [third_at]
    exact ho _ ((strip_iff x u).mp hy)
  unfold mass
  rw [inter_eq_left.mpr (show Icc (-2) 2 ⊆ column third x ⁻¹' Ioi h from
    fun y hy => lt_of_not_ge hh |>.trans_le (hf y hy)),
    inter_eq_left.mpr (show Icc (-2) 2 ⊆ column raw.hill x ⁻¹' Ioi h from
      fun y hy => lt_of_not_ge hh |>.trans_le (ho y hy))]

theorem kept : Columns third raw.hill := by
  intro x hx E hE
  let μ := (volume : Measure ℝ).restrict (Icc (-2) 2)
  haveI : IsFiniteMeasure μ := by unfold μ;infer_instance
  have ha := (col_cont third_ok.smooth.continuous x).measurable
  have hb := (col_cont raw.smooth.continuous x).measurable
  have test {f : ℝ → ℝ} (hf : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
      Measure.map f μ s = mass f s (-2) 2 := by
    rw [Measure.map_apply hf hs,show μ = volume.restrict (Icc (-2) 2) from rfl,
      Measure.restrict_apply' measurableSet_Icc,inter_comm]
    rfl
  have he : Measure.map (column third x) μ = Measure.map (column raw.hill x) μ := by
    apply Measure.ext_of_Iic
    intro h
    rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),test ha measurableSet_Ioi,
      test hb measurableSet_Ioi,above_length hx,Measure.map_apply ha MeasurableSet.univ,
      Measure.map_apply hb MeasurableSet.univ]
    simp
  rw [← test ha hE,← test hb hE,he]

theorem third_columns : Columns third (original false) := kept.trans raw_columns
theorem third_law : Measure.map third ground = lawA :=
  third_columns.law third_ok.smooth.continuous (smooth false).continuous
end Paired.Third
