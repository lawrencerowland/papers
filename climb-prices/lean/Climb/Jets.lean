import Climb.Pattern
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

theorem one_shape :
    ∃ H : Plane → ℝ, ContDiff ℝ ∞ H ∧ ∀ ε ∈ Ioc (0:ℝ) 0.001,
      ∃ f g, witness f g ε ∧ f - g = ε • H :=
  ⟨pattern,pattern_smooth,fun _ h => fixed_family h⟩

theorem derivative_gap (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f - g = ε • pattern) (j : ℕ) (p : Plane) :
    iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j g p = ε • iteratedFDeriv ℝ j pattern p := by
  have ha : ContDiffAt ℝ j f p := (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
  have hb : ContDiffAt ℝ j (-g) p := (hg.neg.of_le (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
  have hc : ContDiffAt ℝ j pattern p := (pattern_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
  rw [sub_eq_add_neg,← iteratedFDeriv_neg_apply,← iteratedFDeriv_add_apply ha hb,← sub_eq_add_neg,
    h,iteratedFDeriv_const_smul_apply hc]

theorem close_through (m : ℕ) {K δ R : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ ε ∈ Ioc (0:ℝ) 0.001, ∃ f g, witness f g ε ∧ R ≤ 0.01/ε ∧
      (∀ p, |f p-g p| < δ) ∧
      (∀ j ≤ m, ∀ p ∈ frame, ‖iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j g p‖ < δ) ∧
      ∀ N : Ruler, ∃ d e, shortestR N f 412 d ∧ shortestR N g 412 e ∧ d ≤ 8.2 ∧ K*d < e := by
  obtain ⟨C,hC,hc⟩ := coefficients m
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min (0.001:ℝ) (min (δ/3)
      (min (0.05/(9*K)) (min (0.01/R) (δ/C)))) from lt_min (by norm_num)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₄
  obtain ⟨h₇,h₈⟩ := lt_min_iff.mp h₆
  have hI : ε ∈ Ioc (0:ℝ) 0.001 := ⟨hε,h₁.le⟩
  obtain ⟨f,g,h,hh⟩ := fixed_family hI
  have hu : R ≤ 0.01/ε := (le_div_iff₀ hε).mpr (by linarith [(lt_div_iff₀ hR).mp h₇])
  refine ⟨ε,hI,f,g,h,hu,fun p => (h.2.1 p).trans_lt (by linarith),?_,?_⟩
  · intro j hj p hp
    rw [derivative_gap h.1.1.1.1.smooth h.1.1.1.2.1.smooth hh j p,
      norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hc j hj p hp) hε.le).trans_lt ((lt_div_iff₀ hC).mp h₈)
  intro N
  obtain ⟨d,e,hd,he,hd',he'⟩ := h.gap N (show (412:ℝ) ∈ Icc 412 (412+ε) from
    ⟨le_rfl,by linarith⟩)
  have hk := (lt_div_iff₀ (by positivity : 0 < 9*K)).mp h₅
  refine ⟨d,e,hd,he,hd',?_⟩
  exact lt_of_lt_of_le (show K*d < 0.05/ε from lt_trans
    (by nlinarith : K*d < 9*K) ((lt_div_iff₀ hε).mpr (by linarith))) he'

end Climb.Map
