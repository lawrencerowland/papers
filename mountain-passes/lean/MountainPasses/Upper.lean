import MountainPasses.Slices

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient

namespace MountainPasses


namespace Twin


/-! Fubini estimates for the two slicing directions. Constants are independent
of both the scale and the normalized modulus. -/

variable {ω : ℝ → ℝ} {ρ ε : ℝ}

theorem abs_int (g : ℝ → ℝ≥0∞) (hρ : 0 < ρ) :
    (∫⁻ x in (fun x : ℝ => |x|) ⁻¹' Ioc ρ 1, g |x|) ≤
      2 * ∫⁻ x in Ioo ρ 1, g x := by
  let S := Ioc ρ (1:ℝ)
  let T := (fun x : ℝ => -x) ⁻¹' S
  have hs : MeasurableSet S := measurableSet_Ioc
  have ht : MeasurableSet T := hs.preimage measurable_neg
  have hu : (fun x : ℝ => |x|) ⁻¹' S ⊆ S ∪ T := by
    intro x hx
    change |x| ∈ S at hx
    rcases le_total 0 x with hh|hh
    · left
      rwa [abs_of_nonneg hh] at hx
    · right
      rwa [abs_of_nonpos hh] at hx
  have hi : (∫⁻ x in S, g |x|) = ∫⁻ x in Ioo ρ 1, g x := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun hs (fun _ hx => congrArg g (abs_of_pos (hρ.trans hx.1)))
  have hj : (∫⁻ x in T, g |x|) = ∫⁻ x in S, g |x| := by
    rw [← lintegral_indicator ht, ← lintegral_indicator hs, ← lintegral_neg_eq_self
      (μ := volume) (S.indicator (fun x : ℝ => g |x|))]
    apply lintegral_congr
    intro x
    by_cases hx : -x ∈ S
    · rw [indicator_of_mem (show x ∈ T from hx),indicator_of_mem hx, abs_neg]
    · rw [indicator_of_notMem (show x ∉ T from hx),indicator_of_notMem hx]
  refine (lintegral_mono_set hu).trans ((lintegral_union_le _ S T).trans ?_)
  rw [hj,hi,two_mul]

theorem volume_inner (hρ : 0 < ρ) (hle : ρ^2 / 2 ≤ ε) :
    volume (innerBox ρ) ≤ ENNReal.ofReal (16*ε) := by
  rw [innerBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

variable (h : Modulus ω)
include h

theorem volume_central (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : primitive ω ρ = ε) :
    volume (central ω ρ ε) ≤ ENNReal.ofReal (256*ε) * ∫⁻ t in Ioo ρ 1, reciprocal ω t := by
  let S := (fun x : ℝ => |x|) ⁻¹' Ioc ρ 1
  have hm : MeasurableSet S := measurableSet_Ioc.preimage continuous_id.abs.measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_central h)]
  calc
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (128*ε) * reciprocal ω |x| := by
      rw [← lintegral_indicator hm]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact central_slice h hρ hρ' he hx
      · have hv : Prod.mk x ⁻¹' central ω ρ ε = ∅ := by
          apply eq_empty_of_forall_notMem
          intro y hy
          exact hx ⟨hy.1,hy.2.1⟩
        dsimp only
        rw [hv,measure_empty]
        exact zero_le _
    _ ≤ ENNReal.ofReal (128*ε) * (2 * ∫⁻ t in Ioo ρ 1, reciprocal ω t) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (abs_int (reciprocal ω) hρ) (zero_le _)
    _ = _ := by
      rw [← mul_assoc, show 256*ε = 128*ε * 2 by ring, ENNReal.ofReal_mul' (show (0:ℝ) ≤ 2 by norm_num)]
      norm_num

theorem volume_outer (hε : 0 < ε) :
    volume (outer ω ε) ≤ ENNReal.ofReal (256*ε) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurable_outer h)]
  calc
    _ ≤ ∫⁻ _ in Icc (-1:ℝ) 1, ENNReal.ofReal (128*ε) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ Icc (-1:ℝ) 1
      · rw [indicator_of_mem hy]
        exact outer_slice h hε y
      · have hv : (fun x => (x,y)) ⁻¹' outer ω ε = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          exact hy (abs_le.mp hx.2.1)
        dsimp only
        rw [hv,measure_empty]
        exact zero_le _
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem band_volume (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (he : primitive ω ρ = ε) :
    (volume (band (terrain ω) 0 ε)).toReal ≤
      272 * ε + 256 * ε * (∫ r in ρ..1, 1 / ω r) := by
  let T := ∫⁻ t in Ioo ρ 1, reciprocal ω t
  have ht : T ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Icc_self) (h.tail_finite hρ)).ne
  have htc : T.toReal = ∫ t in ρ..1, 1 / ω t :=
    (interval_eq_lower hρ' (h.reciprocal_continuous hρ.le le_rfl)
      (fun r hr => div_nonneg zero_le_one (h.pos (hρ.trans hr.1) hr.2.le).le)).symm
  have hm : MeasurableSet ((innerBox ρ ∪ central ω ρ ε) ∪ outer ω ε) :=
    ((measurableSet_Icc.prod measurableSet_Icc).union (measurable_central h)).union
      (measurable_outer h)
  have hv : volume (band (terrain ω) 0 ε) ≤
      ENNReal.ofReal (16*ε) + ENNReal.ofReal (256*ε) * T + ENNReal.ofReal (256*ε) := by
    refine (measure_mono (cover h hρ hρ' he)).trans ?_
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet]
    refine (measure_union_le _ _).trans (add_le_add ?_ (volume_outer h hε))
    exact (measure_union_le _ _).trans (add_le_add
      (volume_inner hρ ((h.primitive_sq ⟨hρ.le,hρ'⟩).trans_eq he))
      (volume_central h hρ hρ' he))
  have hc := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 256*ε)) ht
  have hd := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top (r := 16*ε),hc⟩
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd,ENNReal.ofReal_ne_top⟩) hv
  rw [ENNReal.toReal_add hd ENNReal.ofReal_ne_top,ENNReal.toReal_add ENNReal.ofReal_ne_top hc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),htc] at hreal
  linarith

/-- Equation (3), with a numerical constant valid throughout the normalized class. -/
theorem equation_three (hε : 0 < ε) (hε' : ε < 1/2) :
    density (law (terrain ω)) 0 ε ≤
      (136 / π) * (1 + ∫ r in radius ω ε..1, 1 / ω r) := by
  obtain ⟨hρ,he⟩ := h.radius_spec hε (hε'.trans_le h.half_le)
  have hb := band_volume h hε hρ.1 hρ.2.le he
  have hn : 0 ≤ ∫ r in radius ω ε..1, 1 / ω r := by
    rw [interval_eq_lower hρ.2.le (h.reciprocal_continuous hρ.1.le le_rfl)
      (fun r hr => div_nonneg zero_le_one (h.pos (hρ.1.trans hr.1) hr.2.le).le)]
    exact ENNReal.toReal_nonneg
  rw [density_area (regular h).cont]
  have hp := Real.pi_pos
  field_simp
  nlinarith [mul_nonneg hε.le hn]

end Twin
end MountainPasses
