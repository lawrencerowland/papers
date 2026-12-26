import Water.TaylorCert

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Calibrate
open Paired Paired.Sard

open Last Thread Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


theorem cutoff_lower : (99.32937313:ℝ) ≤ cutoff := by
  let p := wall 0.11574561 - 0.11574561 * grad 0.11574561
  have hp : 187.9892675 ≤ p := by unfold p;linarith [test_values.1.1,test_values.2.2]
  have hb := test_widths.1.2
  have ho := test_widths.1.1
  have hq : 12.8391463 ≤ p + spanSq 99.32937313 * grad 0.11574561 := by
    have he := mul_le_mul_of_nonneg_left test_values.2.1 ho.le
    linarith
  apply lower_certificate (p := p) (m := grad 0.11574561) (by norm_num)
    ⟨ho,by linarith⟩ (show (0.11574561:ℝ) ∈ window by norm_num [window]) rfl rfl
    (by linarith) (by linarith)
  have he := pow_le_pow_left₀ ho.le hb 2
  linarith [mul_le_mul hp hq (by norm_num) (by linarith)]

theorem cutoff_upper : cutoff < 99.32937314 := by
  have hb := test_widths.2
  apply upper_certificate (by norm_num) hb.2
    (show (0.11574561:ℝ) ∈ Ioc 0 (spanSq 99.32937314) from ⟨by norm_num,by linarith [hb.1]⟩)
  linarith [pow_le_pow_left₀ (by linarith [test_values.1.1] : (0:ℝ) ≤ wall 0.11574561)
    test_values.1.2 2,hb.1]

/-- Horizontal units in the construction are kilometres. -/
theorem certified :
    cutoff ∈ Ico (99.32937313:ℝ) 99.32937314 ∧
      1000 * Echo.radius cutoff ∈ Ioo (21.977500:ℝ) 21.977503 := by
  exact ⟨⟨cutoff_lower,cutoff_upper⟩,by
    linarith [radius_mono cutoff_lower,bracket_lower.1],by
    linarith [radius_mono cutoff_upper.le,bracket_upper.2]⟩

end Water.Calibrate
