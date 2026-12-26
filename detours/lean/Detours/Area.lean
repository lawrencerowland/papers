import Detours.Distance

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


variable {a A r₀ : ℝ} {f : Plane → ℝ}

def Thin (f : Plane → ℝ) (a A r₀ : ℝ) :=
  ∀ r ∈ Ioo 0 r₀, law f (band (bestPass f) r) ≤ ENNReal.ofReal (A*r^a)

theorem extend_thin (hf : Admissible f) (ha : 0 < a) (hA : 0 ≤ A) (hr : 0 < r₀)
    (h : Thin f a A r₀) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 ≤ B ∧
      ∀ r > 0, law f (band (bestPass f) r) ≤ ENNReal.ofReal (B*r^b) := by
  let b := min a 1
  let t := min r₀ 1
  have hb : 0 < b := lt_min ha zero_lt_one
  have ht : 0 < t := lt_min hr zero_lt_one
  refine ⟨b,max A (16/t^b),hb,min_le_right _ _,hA.trans (le_max_left _ _),?_⟩
  intro r hp
  rcases lt_or_ge r t with he|he
  · apply (h r ⟨hp,he.trans_le (min_le_left _ _)⟩).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hp (he.le.trans (min_le_right _ _)) (min_le_left _ _))
      (by positivity) (hA.trans (le_max_left _ _)))
  apply (area hf _).trans
  rw [← ENNReal.ofReal_ofNat (n := 16)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A (16/t^b))
    (show 0 ≤ r^b by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le he hb.le) (by norm_num)

/-- A positive power saving in a two-sided band implies a finite crossing at equality. -/
theorem thin_crossing (hf : Admissible f) (ha : 0 < a) (hA : 0 ≤ A) (hr : 0 < r₀)
    (h : Thin f a A r₀) : ∃ D, crosses f (bestPass f) D := by
  obtain ⟨b,B,hb,hb',hB,hc⟩ := extend_thin hf ha hA hr h
  obtain ⟨k,M,hm,hg,hk⟩ := choose_grid hf hb
  refine ⟨k*(8 + 12*B*(M*4^k)^b),close_floor hf.smooth.continuous ?_⟩
  intro δ hd
  exact longer (attained hf hd).1 (at_scale hf hm hg hd hB hb' hk
    fun z hz => hc _ (add_pos hd hz))

theorem heavy (hf : Admissible f) (hn : ¬ ∃ D, crosses f (bestPass f) D)
    (ha : 0 < a) (hA : 0 ≤ A) (hr : 0 < r₀) :
    ∃ r ∈ Ioo 0 r₀, ENNReal.ofReal (A*r^a) < law f (band (bestPass f) r) := by
  by_contra! h
  exact hn (thin_crossing hf ha hA hr h)
end Detours
