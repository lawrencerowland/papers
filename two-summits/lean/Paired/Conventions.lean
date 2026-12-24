import Paired.Three
/-! Two conventions from §8. A neighbourhood suffices for smoothness.
The law on the square uses actual area, without the disc normalisation. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace Paired
open Sard

structure LocalTerrain (f : Plane → ℝ) : Prop where
  smooth : ∃ U, IsOpen U ∧ frame ⊆ U ∧ ContDiffOn ℝ ∞ f U
  rim : ∀ p ∈ frame, p ∉ Sard.inner → f p = 0
  pos : ∀ p ∈ Sard.inner, 0 < f p
  left : f (-1,-1) = 800
  right : f (1,1) = 800
  maxima : ∀ p ∈ frame, IsLocalMaxOn f frame p ↔ p = (-1,-1) ∨ p = (1,1)

theorem local_representative {f : Plane → ℝ} (h : LocalTerrain f) :
    ∃ g, Admissible g ∧ EqOn g f frame ∧ Measure.map g ground = Measure.map f ground ∧
      floors g = floors f := by
  obtain ⟨U,ho,hu,hs⟩ := h.smooth
  obtain ⟨g,hg,he⟩ := smooth_extension ho hu hs
  refine ⟨g,⟨hg,fun p hp hn => (he hp).trans (h.rim p hp hn),
    fun p hp => (h.pos p hp).trans_eq (he (inner_sub hp)).symm,
    (he (by norm_num [frame,Prod.le_def] : ((-1:ℝ),(-1:ℝ)) ∈ frame)).trans h.left,
    (he (by norm_num [frame,Prod.le_def] : ((1:ℝ),(1:ℝ)) ∈ frame)).trans h.right,?_⟩,
    he,?_,?_⟩
  · intro p hp
    exact ((he.eventuallyEq.filter_mono (le_principal_iff.mpr self_mem_nhdsWithin)).isLocalMaxOn_iff hp).trans
      (h.maxima p hp)
  · rw [ground,square_eq]
    exact Measure.map_congr (ae_restrict_of_forall_mem measurableSet_Icc fun _ h => he h)
  ext r
  constructor
  · rintro ⟨X,Y,hw,hb⟩
    exact ⟨X,Y,hw,fun t ht => (hb _ ht).trans_eq (he (walk_in hw ht))⟩
  rintro ⟨X,Y,hw,hb⟩
  exact ⟨X,Y,hw,fun t ht => (hb _ ht).trans_eq (he (walk_in hw ht)).symm⟩

theorem neighbourhood_choices (μ : Measure ℝ) :
    choices μ = {s | ∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧ bestPass f = s} := by
  ext s
  constructor
  · rintro ⟨f,h,hμ,hb⟩
    exact ⟨f,⟨⟨univ,isOpen_univ,subset_univ _,h.smooth.contDiffOn⟩,h.rim,h.pos,h.left,
      h.right,h.maxima⟩,hμ,hb⟩
  rintro ⟨f,h,hμ,hb⟩
  obtain ⟨g,hg,_,he,he'⟩ := local_representative h
  exact ⟨g,hg,he.trans hμ,(congrArg sSup he').trans hb⟩

open MountainPasses

theorem divergent_trace {μ : Measure ℝ} {s : ℝ} (hs : s ∈ choices μ) :
    Tendsto (fun ε => μ.real (Ioo (s-ε) (s+ε))/(2*ε)) (𝓝[>] 0) atTop := by
  obtain ⟨f,h,rfl,he⟩ := hs
  have hp : 0 < s := he ▸ (pass_inside h).1
  have hm : Modulus id :=
    ⟨continuousOn_id,fun _ _ _ _ hh => hh,concaveOn_id (convex_Icc _ _),rfl,rfl⟩
  have hc := lifted_smooth h hp
  have ht := infinite_density (smooth_regular hc) hm osgood_id (lifted_pass h he)
  refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop
    (by positivity : (0:ℝ) < Real.pi*16))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hp)] with ε hε
  have hx : volume (slab f frame s ε) ≠ ⊤ :=
    ne_top_of_le_ne_top frame_compact.measure_ne_top (measure_mono inter_subset_left)
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (lift_band h hp hε.2)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),band_law h] at hb
  rw [density_area hc.continuous.continuousOn,← Real.ball_eq_Ioo,Measure.real_def,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith [hε.1])
  rw [← mul_assoc,show Real.pi*16*(1/Real.pi) = 16 by field_simp]
  linarith

end Paired
