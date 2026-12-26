import Detours.ExpenseCount

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {d B t a M η : ℝ} {k : ℕ} {f : Plane → ℝ}

def readings (f : Plane → ℝ) := law (slope f) + law (slope (other f))

theorem swapped (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (other f) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)

theorem readings_bound (hf : ContDiff ℝ ∞ f) (S : Set ℝ) : readings f S ≤ 32 := by
  apply (measure_mono (subset_univ _)).trans
  rw [readings,Measure.add_apply,law,law,
    Measure.map_apply (slope_smooth hf).continuous.measurable MeasurableSet.univ,
    Measure.map_apply (slope_smooth (swapped hf)).continuous.measurable MeasurableSet.univ,
    preimage_univ,preimage_univ,Water.Detour.mass]
  norm_num

def Lines (f : Plane → ℝ) (k : ℕ) (M : ℝ) :=
  ∀ x ∈ strip, ∀ t, FlatOn (fun y => slope f (x,y)) k M t

theorem lines_exist (hf : ContDiff ℝ ∞ f) (hk : 0 < k) :
    ∃ M, 0 < M ∧ Lines f k M ∧ Lines (other f) k M := by
  obtain ⟨M,hm,hg⟩ := grid_exists (slope_smooth hf) hk
  obtain ⟨N,_,hg'⟩ := grid_exists (slope_smooth (swapped hf)) hk
  exact ⟨max M N,hm.trans_le (le_max_left _ _),
    fun x hx t => raise (hg.1 x hx t) (le_max_left _ _),
    fun x hx t => raise (hg'.1 x hx t) (le_max_right _ _)⟩

theorem tilt_scan (hf : ContDiff ℝ ∞ f) (hm : 0 < M) (hk : 0 < k)
    (hx : Lines f k M) (hy : Lines (other f) k M)
    (he : Can (tilt f t) P Q d B) (h : Shortest (tilt f t) d B) :
    ENNReal.ofReal d ≤ (k : ℝ≥0∞) * (8 + 2 * ∫⁻ z, toll M k t z ∂readings f) := by
  obtain ⟨T,hT⟩ := he
  have h1 := count_tilt hf h T hT hm hk fun x hh => hx x hh t
  have h2 := h.swap
  have h3 : Account (other (tilt f t) ∘ T.swap.go) 0 d B := hT
  rw [swap_tilt] at h2 h3
  have h4 := count_tilt (swapped hf) h2 T.swap h3 hm hk fun x hh => hy x hh t
  apply (variation_bound T hT h).trans
  apply (add_le_add h1 h4).trans
  rw [readings,lintegral_add_measure,← mul_add,add_add_add_comm,show (4:ℝ≥0∞)+4=8 by norm_num]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (le_mul_of_one_le_left bot_le (by norm_num))) bot_le

/-- One slope works at once for every feasible descent budget. -/
theorem affordable (hf : ContDiff ℝ ∞ f) (hm : 0 < M) (hk : 0 < k)
    (hx : Lines f k M) (hy : Lines (other f) k M)
    (ha : 0 < a) (ha' : a ≤ 1) (hka : 2 ≤ (k:ℝ)*a) (hη : 0 < η) :
    ∃ t, |t| ≤ η ∧ ∀ B d, Can (tilt f t) P Q d B → Shortest (tilt f t) d B →
      d ≤ k * (8 + 12*(32/η^a)*(M*4^k)^a) + 1 := by
  haveI : IsFiniteMeasure (readings f) :=
    ⟨(readings_bound hf _).trans_lt (by norm_num)⟩
  have hu (b) (hb : 0 < b) : readings f (band 0 (η+b)) ≤
      ENNReal.ofReal ((32/η^a) * (η+b)^a) := by
    apply (readings_bound hf _).trans
    rw [← ENNReal.ofReal_ofNat (n := 32)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hη.le (by linarith) ha.le) (by norm_num)
  by_contra! hn
  have hh := bound (d := k * (8 + 12*(32/η^a)*(M*4^k)^a) + 1)
    hm hη (by positivity) ha' hka hu (by
      intro t ht
      obtain ⟨B,d,he,hl,hd⟩ := hn t (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      exact (ENNReal.ofReal_le_ofReal hd.le).trans (tilt_scan hf hm hk hx hy he hl))
  linarith

end Descent
end Detours
