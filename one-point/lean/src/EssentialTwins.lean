import SplittingMarks
/-! The full inverse image of the plan is irredundant. Two distinct indispensable marks coalesce after a single move. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {X : Type} [TopologicalSpace X] {T : X → X} {a x y : X} {f : X → Bool} {K : Set X}
variable {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem lift_minimal (c : Continuous T) (m : Minimal T) (l : quietOff f a)
    (s : twoSides K a f) (h : onlyNow T K a) (u : x ∈ avoids T a)
    (v : irredundant T x K) :
    irredundant (go c f a) (regularLift f u) (above K T f a) := by
  refine ⟨up forgetBit_cont (forgetBit_comm c f a) (forget_onto m f u) v.1,?_⟩
  intro J b e
  have d := down forgetBit_cont (forgetBit_comm c f a) e
  have r := v.2 _ (image_subset_iff.mpr (show MapsTo forgetBit J K from fun _ w => b w)) d
  exact Subset.antisymm b (above_essential c l s h e.1 r)

theorem split_twins (c : Continuous T) (m : Minimal T) (l : quietOff f a)
    (s : twoSides K a f) (h : onlyNow T K a) (u : x ∈ avoids T a)
    (v : irredundant T x K) :
    ∃ y ∈ above K T f a, ∃ z ∈ above K T f a, y ≠ z ∧ go c f a y = go c f a z := by
  have d := (lift_minimal c m l s h u v).1.1
  have w : forgetBit '' above K T f a = K :=
    image_preimage_eq _ (forget_onto m f u)
  obtain ⟨y,b,p,q⟩ := both_needed c l s d w false
  obtain ⟨z,e,r,t⟩ := both_needed c l s d w true
  refine ⟨y,b,z,e,?_,away_positive c l (h _ b) (p.trans r.symm)⟩
  rintro rfl
  exact Bool.false_ne_true (q.symm.trans t)

theorem twins_not_finite (c : Continuous T) (b : irredundant T x K)
    (s : ∃ y ∈ K, ∃ z ∈ K, y ≠ z ∧ T y = T z) : K.Infinite ∧ ¬separateOn T K := by
  obtain ⟨y,u,z,l,e,w⟩ := s
  have h : ¬separateOn T K := fun r => e (r _ (time_in T 1) u l w)
  exact ⟨fun f => h (finite_separated c f b),h⟩
end
end Lens

#print axioms Lens.lift_minimal
#print axioms Lens.split_twins
#print axioms Lens.twins_not_finite
