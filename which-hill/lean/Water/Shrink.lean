import Water.Dwell

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

open Real
variable {μ : Measure ℝ}

theorem shrink (s h : ℝ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal √δ * weight δ s h) (𝓝[>] 0) (𝓝 0) := by
  by_cases hh : h < s
  · have hm : Tendsto (fun δ : ℝ => (√δ)*(1/√(s-h))) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (continuous_sqrt.mul continuous_const :
        Continuous fun δ : ℝ => √δ * (1/√(s-h))).tendsto 0
    have he := ENNReal.tendsto_ofReal hm
    rw [ENNReal.ofReal_zero] at he
    apply he.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (sub_pos.mpr hh))] with δ hδ
    rw [weight,if_pos hh,max_eq_right hδ.le,ENNReal.ofReal_mul (sqrt_nonneg _)]
  simpa only [weight,if_neg hh,mul_zero] using
    (tendsto_const_nhds (x := (0:ℝ≥0∞)) (f := 𝓝[>] (0:ℝ)))

theorem shrink_sum [IsFiniteMeasure μ] (s : ℝ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal √δ * ∫⁻ h, weight δ s h ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hm (δ) : Measurable (fun h => ENNReal.ofReal √δ * weight δ s h) :=
    measurable_const.mul (weight_m δ s)
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᵐ h : ℝ ∂μ,
      ENNReal.ofReal √δ * weight δ s h ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hd : 0 < δ := hδ
    filter_upwards with h
    apply (mul_le_mul_of_nonneg_left (weight_le hd s h)
      (show 0 ≤ ENNReal.ofReal √δ from bot_le)).trans
    rw [← ENNReal.ofReal_mul (sqrt_nonneg _),mul_one_div,
      div_self (sqrt_pos.mpr hd).ne', ENNReal.ofReal_one]
  have hh' := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0:ℝ))
    (F := fun δ h => ENNReal.ofReal √δ * weight δ s h) (f := fun _ => 0)
    (fun _ => 1) (Eventually.of_forall hm) hh (by simp [measure_ne_top])
    (Eventually.of_forall (shrink s))
  simpa only [lintegral_const_mul _ (weight_m _ _),lintegral_zero] using hh'

theorem fixed_law [IsFiniteMeasure μ] (C s : ℝ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal √δ * detour C δ s μ) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun δ : ℝ => ENNReal.ofReal √δ * 8) (𝓝[>] 0) (𝓝 0) := by
    have hh := ENNReal.tendsto_ofReal ((continuous_sqrt.mul continuous_const :
      Continuous fun δ : ℝ => √δ*8).tendsto 0)
    simp only [sqrt_zero,zero_mul,ENNReal.ofReal_zero,ENNReal.ofReal_mul (sqrt_nonneg _),
      ENNReal.ofReal_ofNat] at hh
    exact tendsto_nhdsWithin_of_tendsto_nhds hh
  have ht := (ENNReal.tendsto_mul (a := 4*ENNReal.ofReal C) (b := 0)
    (Or.inr (by simp)) (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))).comp
    (tendsto_const_nhds.prodMk_nhds (shrink_sum (μ := μ) s))
  rw [mul_zero] at ht
  have hh := hs.add ht
  rw [zero_add] at hh
  apply hh.congr'
  exact Eventually.of_forall fun δ => by simp only [Function.comp_apply,detour]; ring
end Water.Detour
