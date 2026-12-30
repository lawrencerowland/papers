import Missing.Peaks

/-! Horizontal level sets are null. We can take limits of the areas
of strict superlevel sets, with no continuity assumptions on the target law. -/
noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Paired.Layout Metric
namespace Single
variable {x y z m t : ℝ} {p : Plane}

private theorem avoid {S : Set Plane} (h : MeasurableSet S)
    (hs : ∀ x : ℝ, (Prod.mk x ⁻¹' S).Finite) : ∀ᵐ q ∂ground, q ∉ S := by
  have he : volume S = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply h]
    simp_rw [show ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 from
      fun x => (hs x).measure_zero volume]
    simp
  have he' : ground S = 0 := by
    rw [ground,square_eq,Measure.restrict_apply h]
    exact measure_mono_null inter_subset_left he
  rw [ae_iff]
  simpa only [not_not,setOf_mem_eq] using he'

theorem off_track : ∀ᵐ q ∂ground, q.2 ≠ track q.1 := by
  have hh : MeasurableSet {q : Plane | q.2 = track q.1} :=
    (isClosed_eq continuous_snd (track_smooth.continuous.comp continuous_fst)).measurableSet
  apply avoid hh
  intro x
  exact (Set.finite_singleton (track x)).subset fun _ h => h

private theorem not_x (a : ℝ) : ∀ᵐ q ∂ground, q.1 ≠ a := by
  have he : volume (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  have he' : ground (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans he.le) (zero_le _)
  rw [ae_iff]
  refine measure_mono_null ?_ he'
  intro q h
  exact ⟨not_not.mp h,mem_univ _⟩

theorem almost_inner : ∀ᵐ q ∂ground, q ∈ Sard.inner ∧ q.1 ≠ 0 := by
  have ny (a : ℝ) : ∀ᵐ q ∂ground, q.2 ≠ a := by
    have hh : MeasurableSet {q : Plane | q.2 = a} :=
      (isClosed_eq continuous_snd continuous_const).measurableSet
    exact avoid hh (fun _ => (Set.finite_singleton a).subset fun _ h => h)
  have he : ∀ᵐ q ∂ground, q ∈ frame := by
    rw [ground,square_eq]
    exact ae_restrict_mem measurableSet_Icc
  filter_upwards [he,not_x (-2),not_x 2,ny (-2),ny 2,not_x 0] with q h a b c d f
  exact ⟨⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm a),lt_of_le_of_ne h.2.1 b⟩,
    lt_of_le_of_ne h.1.2 (Ne.symm c),lt_of_le_of_ne h.2.2 d⟩,f⟩

theorem level_null (hm : m ∈ Ioo (0:ℝ) 800) (t : ℝ) (hz : 0 < z) :
    ∀ᵐ p ∂ground, hill m t p ≠ z := by
  have hh : MeasurableSet {q | hill m t q = z} :=
    (isClosed_eq (smooth m t).continuous continuous_const).measurableSet
  apply avoid hh
  intro a
  let L := {y | hill m t (a,y) = z ∧ y ≤ track a}
  let U := {y | hill m t (a,y) = z ∧ track a ≤ y}
  have hi {y : ℝ} (he : hill m t (a,y) = z) : (a,y) ∈ Sard.inner := by
    exact by_contra fun hn => hz.ne (he.symm.trans (rim m t hn)).symm
  have hL : L.Subsingleton := by
    intro y hy w hw
    rcases lt_trichotomy y w with h|h|h
    · exact ((rise hm t (hi hy.1) (Or.inl ⟨h,hw.2⟩)).ne (hy.1.trans hw.1.symm)).elim
    · exact h
    exact ((rise hm t (hi hw.1) (Or.inl ⟨h,hy.2⟩)).ne (hw.1.trans hy.1.symm)).elim
  have hU : U.Subsingleton := by
    intro y hy w hw
    rcases lt_trichotomy y w with h|h|h
    · exact ((rise hm t (hi hw.1) (Or.inr ⟨hy.2,h⟩)).ne (hw.1.trans hy.1.symm)).elim
    · exact h
    exact ((rise hm t (hi hy.1) (Or.inr ⟨hw.2,h⟩)).ne (hy.1.trans hw.1.symm)).elim
  refine (hL.finite.union hU.finite).subset ?_
  intro y hy
  exact (le_total y (track a)).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩)

end Single
end Missing
