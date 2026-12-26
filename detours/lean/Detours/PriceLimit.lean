import Detours.PriceChoice

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Price


open Descent

variable {f : Plane → ℝ} {l d b p : ℝ}

theorem allow (hf : Admissible f) (hl : 0 < l) (h : best f l d b) :
    d ≤ d + l*(b-(800-bestPass f)) ∧
    d + l*(b-(800-bestPass f)) ≤ D f l⁻¹ + 1 := by
  have ht := h.2 _ _ (attained_D hf (inv_pos.mpr hl)).1
  have hb := mul_nonneg hl.le (sub_nonneg.mpr (minimum hf h.1))
  exact ⟨le_add_of_nonneg_right hb,by linarith [mul_inv_cancel₀ hl.ne']⟩

theorem small (hf : Admissible f) (hp : 0 < p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ d b, best f l d b →
      d ≤ d + l*(b-(800-bestPass f)) ∧
      d + l*(b-(800-bestPass f)) < ε * l^p := by
  have ha := ((subpower_D hf p hp).add (vanish hp)).comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  rw [zero_add] at ha
  filter_upwards [ha.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with l h hl
  change l⁻¹^p * D f l⁻¹ + l⁻¹^p < ε at h
  rw [Real.inv_rpow hl.le] at h
  intro d b hb
  have hh := allow hf hl hb
  refine ⟨hh.1,lt_of_le_of_lt hh.2 ?_⟩
  rw [← div_lt_iff₀ (by positivity : 0 < l^p)]
  exact (show (D f l⁻¹ + 1) / l^p = (l^p)⁻¹ * D f l⁻¹ + (l^p)⁻¹ by
    rw [div_eq_mul_inv];ring).trans_lt h

def zoom (R : ℝ → ℝ) (δ : ℝ) := R ((δ⁻¹)^2)

theorem slow {R : ℝ → ℝ}
    (hR : ∀ p : ℝ, 0 < p → Tendsto (fun l : ℝ => R l/l^p) atTop (𝓝 0)) :
    Waves.Subpower (zoom R) := by
  intro p hp
  have ht : Tendsto (fun δ : ℝ => (δ⁻¹)^2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  refine ((hR (p/2) (by positivity)).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  change R (δ⁻¹ ^ 2) / (δ⁻¹ ^ 2)^(p/2) = δ^p * R (δ⁻¹ ^ 2)
  have hx : (δ⁻¹ ^ 2)^(p/2) = (δ^p)⁻¹ := by
    rw [← Real.rpow_natCast_mul (inv_nonneg.mpr hδ.le),show ((2:ℕ):ℝ)*(p/2) = p by
      push_cast;ring,Real.inv_rpow hδ.le]
  rw [hx,div_inv_eq_mul,mul_comm]

end Price
end Detours
