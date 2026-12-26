import Detours.Scan

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


variable {δ b s a M A : ℝ} {μ : Measure ℝ} {k : ℕ}

theorem tax_comm (b : ℝ) (n : ℕ) (t h : ℝ) : tax b n t h = tax b n h t := by
  simp only [tax,indicator,in_band,abs_sub_comm t h]

theorem window {δ : ℝ} (b s : ℝ) (n : ℕ) (h : ℝ) :
    (∫⁻ t in Ioo (s-δ) s, tax b n t h) ≤
      (band s (δ+b)).indicator (fun _ => (2:ℝ≥0∞)^n * ENNReal.ofReal (min δ (2*b))) h := by
  simp_rw [tax_comm b n _ h]
  unfold tax
  rw [setLIntegral_indicator (show MeasurableSet (band _ _) from measurableSet_Icc),setLIntegral_const]
  by_cases hh : h ∈ band s (δ+b)
  · rw [indicator_of_mem hh]
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [ENNReal.ofReal_min,le_min_iff]
    constructor
    · apply (measure_mono inter_subset_right).trans
      rw [Real.volume_Ioo,sub_sub_cancel]
    · apply (measure_mono inter_subset_left).trans
      rw [band,Real.volume_Icc,show h + b - (h-b) = 2*b by ring]
  rw [indicator_of_notMem hh]
  have he : Ioo (s-δ) s ∩ band h b = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨⟨ht,hu⟩,⟨hl,hr⟩⟩
    exact hh ⟨by linarith,by linarith⟩
  rw [inter_comm,he]
  simp

theorem integrated_window [SFinite μ] {δ : ℝ} (b s : ℝ) (n : ℕ) :
    (∫⁻ t in Ioo (s-δ) s, ∫⁻ h, tax b n t h ∂μ) ≤
      (2:ℝ≥0∞)^n * ENNReal.ofReal (min δ (2*b)) * μ (band s (δ+b)) := by
  rw [lintegral_lintegral_swap (tax_meas b n).aemeasurable]
  apply (lintegral_mono (window b s n)).trans
  rw [lintegral_indicator (show MeasurableSet (band _ _) from measurableSet_Icc),setLIntegral_const]


theorem scale_bound (hd : 0 < δ) (hb : 0 < b) (ha : a ≤ 1) :
    min δ (2*b) * (δ+b)^a ≤ 3 * δ * b^a := by
  have hg : 1 ≤ (δ+b)/b := by rw [le_div_iff₀ hb]; linarith
  have hq := Real.rpow_le_rpow_of_exponent_le hg ha
  rw [Real.rpow_one, Real.div_rpow (by positivity) hb.le] at hq
  apply (div_le_iff₀ (by positivity : 0 < b^a)).mp
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ min δ (2*b))).trans
  rw [← mul_div_assoc, div_le_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left δ (2*b)) hb.le,
    mul_le_mul_of_nonneg_right (min_le_right δ (2*b)) hd.le]

theorem shrink_scale (hm : 0 < M) (hk : 2 ≤ (k:ℝ)*a) (n : ℕ) :
    (2:ℝ)^n * (radius M k n)^a ≤ (M * 4^k)^a * (1/2:ℝ)^n := by
  have h : ((1/2:ℝ)^n) ^ ((k:ℝ)*a) ≤ ((1/2:ℝ)^n) ^ (2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) hk
  rw [Real.rpow_natCast_mul (by positivity), Real.rpow_two] at h
  unfold radius
  rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (show 0 ≤ (M*4^k)^a by positivity)) (show 0 ≤ (2:ℝ)^n by positivity)).trans
  rw [sq,← mul_assoc,← mul_assoc, mul_comm ((2:ℝ)^n),mul_assoc ((M*4^k)^a),← mul_pow]
  norm_num


theorem scale_sum [SFinite μ] (hm : 0 < M) (hd : 0 < δ)
    (hA : 0 ≤ A) (ha : a ≤ 1) (hk : 2 ≤ (k:ℝ)*a)
    (h : ∀ b > 0, μ (band s (δ+b)) ≤ ENNReal.ofReal (A * (δ+b)^a)) (n : ℕ) :
    (∫⁻ t in Ioo (s-δ) s, ∫⁻ z, tax (radius M k n) n t z ∂μ) ≤
      ENNReal.ofReal (δ * (3*A*(M*4^k)^a) * (1/2:ℝ)^n) := by
  let b := radius M k n
  have hb : 0 < b := by unfold b radius; positivity
  apply (integrated_window b s n).trans
  apply (mul_le_mul_of_nonneg_left (h b hb) bot_le).trans
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (2:ℝ)^n * min δ (2*b) * (A * (δ+b)^a)
      = (2:ℝ)^n * A * (min δ (2*b) * (δ+b)^a) := by ring
    _ ≤ (2:ℝ)^n * A * (3*δ*b^a) :=
        mul_le_mul_of_nonneg_left (scale_bound hd hb ha) (by positivity)
    _ = δ * (3*A) * ((2:ℝ)^n*b^a) := by ring
    _ ≤ δ * (3*A) * ((M * 4^k)^a * (1/2:ℝ)^n) :=
        mul_le_mul_of_nonneg_left (shrink_scale hm hk n) (by positivity)
    _ = _ := by ring

end Detours
