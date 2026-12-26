import Water.Toll

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open Thread (first later_rise)
open Together (both)

/-! Read all rows off one and the same path. Its accumulated
variation bounds the lateral changes between first visits. A path
with a 400 m bill has to be nondecreasing after first hitting y = 0. -/

theorem counted (h : both (bank 98)) :
    ∃ X V : ℝ → ℝ, (∀ y ∈ times, 400 ≤ bank 98 (X y,y)) ∧
      (∀ y ∈ times, ∀ z ∈ times, y ≤ z → |X z-X y| ≤ V z-V y) ∧
      MonotoneOn (fun y => bank 98 (X y,y)) (Icc 0 1) := by
  obtain ⟨X,Y,hw,hb,hv⟩ := h
  obtain ⟨T,ht,hm,hy⟩ := first hw
  let p := fun t => (X t,Y t)
  let L := variationOnFromTo p times (-1)
  refine ⟨X ∘ T,L ∘ T,fun y h => ?_,?_,?_⟩
  · simpa only [Function.comp_apply,hy _ h] using Together.dry (valid 98) hw hb _ (ht h)
  · intro y h z k e
    have hh := ht h
    have hk := ht k
    have he := hm h k e
    have h' := variationOnFromTo.add hv.locallyBoundedVariationOn
      (show (-1:ℝ) ∈ times by norm_num [times]) hh hk
    have hu : BoundedVariationOn p (times ∩ Icc (T y) (T z)) := hv.mono inter_subset_left
    simp only [Function.comp_apply,L,p,← h',add_sub_cancel_left,variationOnFromTo.eq_of_le _ _ he]
    rw [← Real.dist_eq]
    exact (show dist (X (T z)) (X (T y)) ≤ dist (p (T z)) (p (T y)) from
      le_max_left _ _).trans (hu.dist_le ⟨hk,he,le_rfl⟩ ⟨hh,le_rfl,he⟩)
  let g := fun t => bank 98 (X t,Y t)
  have h₀ : g (-1) = 800 := by unfold g;rw [hw.2.2.1,hw.2.2.2.1,(valid 98).left]
  have hz : (0:ℝ) ∈ times := by norm_num [times]
  have hs : g (T 0) ≤ 400 := by
    have hb' : g (T 0) ≤ level (Y (T 0)) :=
      below (setting 98 (Y (T 0))) _ (hw.2.2.2.2.2.2 (T 0) (ht hz)).2
    rwa [hy _ hz,pass_row] at hb'
  intro y ky z kz k
  have hy' : y ∈ times := ⟨by linarith [ky.1],ky.2⟩
  have hz' : z ∈ times := ⟨by linarith [kz.1],kz.2⟩
  have hh : g (T y) ≤ g (T z) :=
    later_rise hb h₀ hs (ht hz).1 (hm hz hy' ky.1) (hm hy' hz' k) (ht hz').2
  simpa only [g,Function.comp_apply,hy _ hy',hy _ hz'] using hh

end Water.RootRidge
