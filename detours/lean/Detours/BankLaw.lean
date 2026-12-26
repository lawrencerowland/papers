import Detours.BankMap

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {L M : ℝ → ℝ} {N : Plan} {x y c K z z' : ℝ}

theorem narrow_cont (K z : ℝ) : Continuous (narrow K z) := by unfold narrow;fun_prop

theorem mass_top (hk : 256 ≤ K) (hz : |z| ≤ 1) {E : Set ℝ} (h : 0 ∉ E) :
    mass (narrow K z) E (-2) 2 = volume (narrow K 0 ⁻¹' E) := by
  have he : strip ∩ narrow K z ⁻¹' E = (fun x => x + -z) ⁻¹' (narrow K 0 ⁻¹' E) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,narrow,sub_zero,← sub_eq_add_neg]
    refine and_iff_right_of_imp fun hx => ?_
    have hu := abs_lt.mp (inside_width hk (show narrow K z x ≠ 0 from fun he =>
      h (he ▸ (show narrow K z x ∈ E from hx))))
    rw [abs_le] at hz
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact (congrArg volume he).trans (measure_preimage_add_right _ _ _)

theorem complementary (K z : ℝ) {E : Set ℝ} (h : MeasurableSet E) :
    mass (narrow K z) E (-2) 2 = volume strip - mass (narrow K z) Eᶜ (-2) 2 := by
  have hi : strip ∩ narrow K z ⁻¹' Eᶜ ⊆ strip := inter_subset_left
  have hh : MeasurableSet (strip ∩ narrow K z ⁻¹' Eᶜ) :=
    measurableSet_Icc.inter ((narrow_cont K z).measurable h.compl)
  have he : strip ∩ narrow K z ⁻¹' E = strip \ (strip ∩ narrow K z ⁻¹' Eᶜ) := by
    ext x;simp
  exact (congrArg volume he).trans (measure_diff hi hh.nullMeasurableSet
    (lt_of_le_of_lt (measure_mono hi) measure_Icc_lt_top).ne)

theorem narrow_law (hk : 256 ≤ K) (hz : |z| ≤ 1) (hz' : |z'| ≤ 1)
    (E : Set ℝ) (h : MeasurableSet E) :
    mass (narrow K z) E (-2) 2 = mass (narrow K z') E (-2) 2 := by
  by_cases he : 0 ∈ E
  · have hn : 0 ∉ Eᶜ := not_not.mpr he
    rw [complementary K z h,complementary K z' h,mass_top hk hz hn,mass_top hk hz' hn]
  rw [mass_top hk hz he,mass_top hk hz' he]

theorem same_row_law (N : Plan) (hL : Slider L) (hM : Slider M) (y : ℝ)
    (E : Set ℝ) (h : MeasurableSet E) :
    mass (fun x => plain N L (x,y)) E (-2) 2 =
      mass (fun x => plain N M (x,y)) E (-2) 2 := by
  rcases le_or_gt y 0 with hy|hy
  · apply mass_congr; exact fun x _ => (plain_left N L x hy).trans (plain_left N M x hy).symm
  rcases le_or_gt (1/128) y with he|he
  · apply mass_congr; exact fun x _ => old_rows N L M x he
  have hb {Z : ℝ → ℝ} (hZ : Slider Z) : |top Z y (swing N y)| ≤ 1 :=
    (top_bound hZ N (by linarith)).trans (by norm_num [Descent.amplitude])
  have hu : y ∈ Icc (0:ℝ) (1/64) := ⟨hy.le,by linarith⟩
  refine column_cancel (f := crown N L y) (g := crown N M y)
    (narrow_cont _ _) (narrow_cont _ _)
    (show Continuous (fun z => 400+100*S y+300*S (4*y)*z) by fun_prop) ?_
    (narrow_law (wmin y _) (hb hL) (hb hM)) E h
  intro x _
  by_cases hv : crown N L y x = crown N M y x
  · left
    refine ⟨?_,hv⟩
    unfold crown at hv
    simp only [plain,profile,hv]
  right
  have hh : broad (swing N y) x = 1 ∧ |x| ≤ 3/16 := by
    by_cases hx : crown N L y x = 0
    · exact lifted hM he.le (fun hh => hv (hx.trans hh.symm))
    exact lifted hL he.le hx
  exact ⟨upper_row _ hu hh.1 hh.2,upper_row _ hu hh.1 hh.2⟩

end Bank
end Detours
