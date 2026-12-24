import Paired.Bridge

/-! Entry point for the explicit smooth equimeasurable pair.
The compact-set extension in the paper is a conventional mathematical proof. -/
noncomputable section
open Set MeasureTheory TwoSummits
open scoped ContDiff
namespace Paired

theorem two_records :
    (∀ d, ContDiff ℝ ∞ (surface d)) ∧
    (∀ d x y, x = -2 ∨ x = 2 ∨ y = -2 ∨ y = 2 → height d x y = 0) ∧
    (∀ d x y, x ∈ Ioo (-2:ℝ) 2 → y ∈ Ioo (-2:ℝ) 2 → 0 < height d x y) ∧
    (∀ d x y, x ∈ strip → y ∈ strip →
      (IsLocalMaxOn (surface d) (strip ×ˢ strip) (x,y) ↔
        (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1))) ∧
    (∀ d x y, x ∈ strip → y ∈ strip →
      (height d x y = 800 ↔ (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1))) ∧
    (∀ d x, x ∈ strip → IsGreatest (height d x '' strip) (profile x)) ∧
    (∀ x s, MeasurableSet s → mass (height false x) s (-2) 2 = mass (height true x) s (-2) 2) ∧
    Measure.map (observe false) ground = Measure.map (observe true) ground ∧
    Measure.map (surface false) ground = Measure.map (surface true) ground ∧
    (∀ F ∈ Icc (3:ℝ) 4, ∀ E ≤ (800:ℝ), picture false F E = picture true F E ∧
      ∀ p y, front false F E p y ↔ front true F E p y) ∧
    (∀ d L, (∃ X Y, Walk X Y ∧ ∀ t ∈ times, L ≤ height d (X t) (Y t)) ↔ L ≤ saddle d) ∧
    (∀ L, ((∃ X Y, Walk X Y ∧ Within (fun t => height false (X t) (Y t)) L) ↔ 90 ≤ L) ∧
      ((∃ X Y, Walk X Y ∧ Within (fun t => height true (X t) (Y t)) L) ↔ 440 ≤ L)) :=
  ⟨smooth,fun d _ _ => rim d,fun d _ _ => interior d,fun d _ _ => only_two d,
    fun d _ _ => highest d,fun d _ => skyline d,conditional_law,joint_law,height_law,
    fun _ hf _ he => ⟨same_picture hf he,same_front hf he⟩,best_floor,exact_budgets⟩

end Paired
