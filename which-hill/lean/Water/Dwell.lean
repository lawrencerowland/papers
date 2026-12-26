import Water.Average

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

open Real
variable {C δ : ℝ} {μ : Measure ℝ}

def detour (C δ s : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  8 + 4 * ENNReal.ofReal C * ∫⁻ z, weight δ s z ∂μ

theorem integrate [SFinite μ] (hc : 0 ≤ C) (hd : 0 < δ)
    (h : ∀ t ∈ Ioo (s-δ) s, ENNReal.ofReal d ≤ 8 + 2 * ∫⁻ z, price C t z ∂μ) :
    ENNReal.ofReal d ≤ detour C δ s μ := by
  have ha := setLIntegral_mono' (μ := volume) measurableSet_Ioo
    (f := fun _t => ENNReal.ofReal d) (g := fun t => 8 + 2 * ∫⁻ z, price C t z ∂μ) h
  have hmt : Measurable (fun t => ∫⁻ z, price C t z ∂μ) := (prices C).lintegral_prod_right
  rw [setLIntegral_const,lintegral_add_left (measurable_const (a := (8:ℝ≥0∞))),
    setLIntegral_const,lintegral_const_mul _ hmt,
    lintegral_lintegral_swap (prices C).aemeasurable,
    Real.volume_Ioo,sub_sub_cancel] at ha
  have hh : (∫⁻ z, ∫⁻ t in Ioo (s-δ) s, price C t z ∂volume ∂μ) ≤
      ENNReal.ofReal δ * (2 * ENNReal.ofReal C) * ∫⁻ z, weight δ s z ∂μ := by
    rw [← lintegral_const_mul _ (weight_m δ s)]
    exact lintegral_mono fun z =>
      (lintegral_mono_set Ioo_subset_Ioc_self).trans (average_price hd hc s z)
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
  rw [mul_comm]
  apply ha.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by simp : (0:ℝ≥0∞) ≤ 2))).trans
  unfold detour
  exact le_of_eq (by ring)

theorem distance (hf : Admissible f) (hc : 0 < C) (h : Axes (C^2) f)
    (hd : 0 < δ) :
    ∃ d : ℝ, crosses f (bestPass f - δ) d ∧ LeastTime f (bestPass f - δ) d ∧
      ENNReal.ofReal d ≤ detour C δ (bestPass f) (Measure.map f ground) := by
  obtain ⟨d,hu,hm⟩ := fastest hf.smooth.continuous (known hf (sub_lt_self _ hd))
  refine ⟨d,hu,hm,integrate hc.le hd ?_⟩
  intro t ht
  obtain ⟨e,he,hl⟩ := fastest hf.smooth.continuous (known hf ht.2)
  exact (ENNReal.ofReal_le_ofReal (hm e (lower he ht.1.le))).trans
    (transects hf.smooth.continuous hc h he.some hl)

theorem weight_le (hd : 0 < δ) (s z : ℝ) : weight δ s z ≤ ENNReal.ofReal (1/√δ) := by
  unfold weight
  split
  · exact ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (sqrt_pos.mpr hd) (sqrt_le_sqrt (le_max_left _ _)))
  exact bot_le

theorem worst (hf : Admissible f) (hc : 0 < C) (h : Axes (C^2) f) (hd : 0 < δ) :
    ∃ d : ℝ, crosses f (bestPass f - δ) d ∧ d ≤ 8 + 64*C/√δ := by
  obtain ⟨d,hu,_,hx⟩ := distance hf hc h hd
  refine ⟨d,hu,?_⟩
  have hbound : detour C δ (bestPass f) (Measure.map f ground) ≤
      ENNReal.ofReal (8 + 64*C/√δ) := by
    unfold detour
    have hh := lintegral_mono (μ := Measure.map f ground)
      (f := weight δ (bestPass f)) (g := fun _z => ENNReal.ofReal (1/√δ)) (weight_le hd _)
    rw [lintegral_const,Measure.map_apply hf.smooth.continuous.measurable MeasurableSet.univ,
      preimage_univ,mass] at hh
    apply (add_le_add (le_refl (8:ℝ≥0∞))
      (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*ENNReal.ofReal C from bot_le))).trans
    rw [show 8 + 64*C/√δ = 8 + 4*C*((1/√δ)*16) by ring]
    rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity)]
    norm_num
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hx.trans hbound)

theorem weight_cap (δ s z : ℝ) : weight δ s z ≤ weight 0 s z := by
  unfold weight
  split
  next hz =>
    rw [max_eq_right (sub_nonneg.mpr hz.le)]
    exact ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (sqrt_pos.mpr (sub_pos.mpr hz)) (sqrt_le_sqrt (le_max_right _ _)))
  exact le_rfl

theorem close_floor (hf : Continuous f) (h : ∀ δ : ℝ, 0 < δ → crosses f (s-δ) d) :
    crosses f s d := by
  have ht : Tendsto (fun δ : ℝ => (s-δ,d)) (𝓝[>] 0) (𝓝 (s,d)) := by
    have he := (tendsto_const_nhds (x := s)).sub
      (show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    rw [sub_zero] at he
    exact he.prodMk_nhds tendsto_const_nhds
  exact (book hf).mem_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

/-- A one-sided half moment, ignoring any mass at the pass itself. -/
def moment (s : ℝ) (μ : Measure ℝ) := ∫⁻ z, weight 0 s z ∂μ

theorem exact_walk (hf : Admissible f) (hc : 0 < C) (h : Axes (C^2) f)
    (hi : moment (bestPass f) (Measure.map f ground) ≠ ⊤) :
    crosses f (bestPass f) (detour C 0 (bestPass f) (Measure.map f ground)).toReal := by
  apply close_floor hf.smooth.continuous
  intro δ hd
  obtain ⟨d,hu,_,hx⟩ := distance hf hc h hd
  have hm : detour C 0 (bestPass f) (Measure.map f ground) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hi⟩
  apply longer hu
  apply (ENNReal.ofReal_le_iff_le_toReal hm).mp
  exact hx.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (lintegral_mono (weight_cap δ _)) bot_le))

end Water.Detour
