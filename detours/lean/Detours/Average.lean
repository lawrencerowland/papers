import Detours.Window

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


variable {δ s a M A d : ℝ} {μ : Measure ℝ} {k : ℕ} {f : Plane → ℝ}

theorem total [SFinite μ] (hm : 0 < M) (hd : 0 < δ)
    (hA : 0 ≤ A) (ha : a ≤ 1) (hk : 2 ≤ (k:ℝ)*a)
    (h : ∀ b > 0, μ (band s (δ+b)) ≤ ENNReal.ofReal (A * (δ+b)^a)) :
    (∫⁻ t in Ioo (s-δ) s, ∫⁻ z, toll M k t z ∂μ) ≤
      ENNReal.ofReal (δ * (6*A*(M*4^k)^a)) := by
  have hi (t : ℝ) : (∫⁻ z, toll M k t z ∂μ) =
      ∑' n, ∫⁻ z, tax (radius M k n) n t z ∂μ :=
    lintegral_tsum (fun n => (((tax_meas _ n).comp
      (measurable_const.prodMk measurable_id))).aemeasurable)
  simp_rw [hi]
  rw [lintegral_tsum (fun n => ((tax_meas (radius M k n) n).lintegral_prod_right
    (ν := μ)).aemeasurable)]
  apply (ENNReal.tsum_le_tsum (scale_sum hm hd hA ha hk h)).trans
  have hs := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (hs.mul_left (δ * (3*A*(M*4^k)^a))), tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)]
  exact le_of_eq (congrArg _ (by ring))
  
theorem bound [SFinite μ] (hm : 0 < M) (hd : 0 < δ)
    (hA : 0 ≤ A) (ha : a ≤ 1) (hk : 2 ≤ (k:ℝ)*a)
    (h : ∀ b > 0, μ (band s (δ+b)) ≤ ENNReal.ofReal (A * (δ+b)^a))
    (hp : ∀ t ∈ Ioo (s-δ) s, ENNReal.ofReal d ≤
      (k : ℝ≥0∞) * (8 + 2 * ∫⁻ z, toll M k t z ∂μ)) :
    d ≤ k * (8 + 12*A*(M*4^k)^a) := by
  have ht := setLIntegral_mono' (μ := volume) measurableSet_Ioo
    (f := fun _t => ENNReal.ofReal d) (g := fun t =>
      (k : ℝ≥0∞) * (8 + 2 * ∫⁻ z, toll M k t z ∂μ)) hp
  rw [setLIntegral_const,lintegral_const_mul' _ _ (by simp),
    lintegral_add_left (measurable_const (a := (8:ℝ≥0∞))),setLIntegral_const,
    lintegral_const_mul' _ _ (by norm_num),Real.volume_Ioo,sub_sub_cancel] at ht
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
  rw [mul_comm]
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (total hm hd hA ha hk h) bot_le)) bot_le).trans
  rw [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 6*A), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 12*A), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12)]
  norm_num
  exact le_of_eq (by ring)
  
end Detours
