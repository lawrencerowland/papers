import Climb.Scales
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

variable {l w ε : ℝ} {φ : ℝ → ℝ}

theorem offers_equal (hm : matching N f g φ) :
    optimal N f φ d c ↔ optimal N g φ d c := by
  constructor
  · intro h
    obtain ⟨T,hT⟩ := h.1
    exact ((hm d T c).1.mp ⟨T.bill.mpr hT,h⟩).2
  intro h
  obtain ⟨T,hT⟩ := h.1
  exact ((hm d T c).1.mpr ⟨T.bill.mpr hT,h⟩).2

theorem equal_scores (h : witness f g ε) (N : Ruler) (w : ℝ)
    (hl : l ∈ Icc (0:ℝ) (0.01/ε)) (ha : optimal N f (excess w l) a b)
    (hb : optimal N g (excess w l) d c) : a+excess w l b = d+excess w l c := by
  have hw := (offers_equal (h.waivers N w hl)).mp ha
  exact (hw.2 _ _ hb.1).antisymm (hb.2 _ _ hw.1)

/-- Even all waivers at every rate up to a preassigned ceiling do not identify
the constrained distance up to a bounded factor. -/
theorem bounded_rates {K δ R : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ f g, agreementAll f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∀ N : Ruler, (∀ w : ℝ, ∀ l ∈ Icc (0:ℝ) R, matching N f g (excess w l)) ∧
        (∀ φ : ℝ → ℝ, Continuous φ → Monotone φ → ConcaveOn ℝ (Ici 0) φ → matching N f g φ) ∧
        ∃ d e, shortestR N f 412 d ∧ shortestR N g 412 e ∧ d ≤ 8.2 ∧ K*d < e := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min (0.001:ℝ) (min (δ/3)
      (min (0.05/(9*K)) (0.01/R))) from lt_min (by norm_num)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₄
  obtain ⟨f,g,h⟩ := construct (show ε ∈ Ioc (0:ℝ) 0.001 from ⟨hε,h₁.le⟩)
  refine ⟨f,g,h.1,fun p => (h.2.1 p).trans_lt (by linarith),?_⟩
  intro N
  have hu : R ≤ 0.01/ε := (le_div_iff₀ hε).mpr (by linarith [(lt_div_iff₀ hR).mp h₆])
  refine ⟨fun w l hl => h.waivers N w ⟨hl.1,hl.2.trans hu⟩,
    fun φ hc hm hφ => (h.2.2 N).2 φ hc hm (.inr hφ),?_⟩
  obtain ⟨d,e,hd,he,hd',he'⟩ := h.gap N (show (412:ℝ) ∈ Icc 412 (412+ε) from
    ⟨le_rfl,by linarith⟩)
  have hk := (lt_div_iff₀ (by positivity : 0 < 9*K)).mp h₅
  refine ⟨d,e,hd,he,hd',?_⟩
  exact lt_of_lt_of_le (show K*d < 0.05/ε from lt_trans
    (by nlinarith : K*d < 9*K) ((lt_div_iff₀ hε).mpr (by linarith))) he'

end Climb.Map
