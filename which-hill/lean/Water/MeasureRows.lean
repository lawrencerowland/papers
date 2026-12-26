import Water.Exact
import Water.Rings

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

open Wrap Spiral
variable {u v x y z : ℝ}

/-! Slide a bump without recording where on the chord it sits. The
area argument handles atoms and every Borel set of heights. -/

def moved (p x : ℝ) := bump (x-p)

theorem moved_cont (p : ℝ) : Continuous (moved p) := by unfold moved bump;fun_prop

theorem mass_pos {p : ℝ} (hp : |p| ≤ 1) {E : Set ℝ} (h : 0 ∉ E) :
    mass (moved p) E (-2) 2 = volume (bump ⁻¹' E) := by
  have he : strip ∩ moved p ⁻¹' E = (fun x => x + -p) ⁻¹' (bump ⁻¹' E) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,moved,← sub_eq_add_neg]
    refine and_iff_right_of_imp fun hx => ?_
    have hu := abs_lt.mp (bump_in (show bump (x-p) ≠ 0 from fun he => h (he ▸ hx)))
    rw [abs_le] at hp
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact (congrArg volume he).trans (measure_preimage_add_right _ _ _)

theorem mass_comp (p : ℝ) {E : Set ℝ} (h : MeasurableSet E) :
    mass (moved p) E (-2) 2 = volume strip - mass (moved p) Eᶜ (-2) 2 := by
  have hi : strip ∩ moved p ⁻¹' Eᶜ ⊆ strip := inter_subset_left
  have hh : MeasurableSet (strip ∩ moved p ⁻¹' Eᶜ) :=
    measurableSet_Icc.inter ((moved_cont p).measurable h.compl)
  have he : strip ∩ moved p ⁻¹' E = strip \ (strip ∩ moved p ⁻¹' Eᶜ) := by
    ext x;simp
  exact (congrArg volume he).trans (measure_diff hi hh.nullMeasurableSet
    (lt_of_le_of_lt (measure_mono hi) measure_Icc_lt_top).ne)

theorem shift_law {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (E : Set ℝ) (h : MeasurableSet E) :
    mass (moved p) E (-2) 2 = mass (moved q) E (-2) 2 := by
  by_cases hz : 0 ∈ E
  · have he : 0 ∉ Eᶜ := not_not.mpr hz
    rw [mass_comp p h,mass_comp q h,mass_pos hp he,mass_pos hq he]
  rw [mass_pos hp hz,mass_pos hq hz]

theorem row_law (u v y : ℝ) (E : Set ℝ) (h : MeasurableSet E) :
    mass (fun x => raw u (x,y)) E (-2) 2 = mass (fun x => raw v (x,y)) E (-2) 2 := by
  rcases le_total y 0 with h₀|h₀
  · apply mass_congr
    intro x hx
    exact (left_side u x h₀).trans (left_side v x h₀).symm
  refine column_cancel (moved_cont (east u y)) (moved_cont (east v y))
    (show Continuous (fun t => foot y+extra y*t) by fun_prop) ?_
    (shift_law (east_bdd _ _) (east_bdd _ _)) E h
  intro x _
  simp only [right_side _ _ h₀,moved]
  by_cases he : taper x = 1
  · right;rw [he,one_mul,one_mul];exact ⟨rfl,rfl⟩
  have hh (r : ℝ) : bump (x-east r y) = 0 := by
    by_contra hn
    exact he (taper_at (east_bdd _ _) hn)
  left;simp [hh]

def across : Warp where
  map := Homeomorph.prodComm ℝ ℝ
  smooth := contDiff_snd.prodMk contDiff_fst
  backward := contDiff_snd.prodMk contDiff_fst
  square := by
    rintro ⟨x,y⟩
    rw [← square_eq]
    exact and_comm
  inside := by rintro ⟨x,y⟩;exact and_comm
  left := rfl
  right := rfl

theorem row_columns (u v : ℝ) :
    Columns (raw u ∘ across.map) (raw v ∘ across.map) :=
  fun y _ E h => row_law u v y E h

end Water.Last
