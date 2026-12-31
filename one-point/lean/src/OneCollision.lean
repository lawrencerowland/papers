import ProximityLift
/-! The unique pair of different marks which is proximal coalesces after the first step. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {X : Type} [TopologicalSpace X] {T : X → X} {a x y : X} {f : X → Bool} {K : Set X}
variable {n : ℕ}
variable [CompactSpace X] [T2Space X]

def oneCollision (T : X → X) (K : Set X) :=
  ∃ y ∈ K, ∃ z ∈ K, y ≠ z ∧ T y = T z ∧
    ∀ u ∈ K, ∀ v ∈ K, u ≠ v → meetAt T u v → (u = y ∧ v = z) ∨ (u = z ∧ v = y)

theorem single_collision (c : Continuous T) (m : Minimal T) (l : quietOff f a)
    (s : twoSides K a f) (h : onlyNow T K a) (u : x ∈ avoids T a)
    (v : irredundant T x K) (r : separateOn T K) :
    oneCollision (go c f a) (above K T f a) := by
  have d := (lift_minimal c m l s h u v).1.1
  have w : forgetBit '' above K T f a = K :=
    image_preimage_eq _ (forget_onto m f u)
  obtain ⟨y,b,p,q⟩ := both_needed c l s d w false
  obtain ⟨z,e,i,t⟩ := both_needed c l s d w true
  have l₁ : y ≠ z := by
    rintro rfl
    exact Bool.false_ne_true (q.symm.trans t)
  refine ⟨y,b,z,e,l₁,away_positive c l (h _ b) (p.trans i.symm),?_⟩
  intro j g k n ne prox
  obtain ⟨g',b',p'⟩ := (lift_meet c l (h _ s.1)).mp prox
  have m' := r g' b' (show forgetBit j ∈ K from g) (show forgetBit k ∈ K from n) p'
  have j₀ : forgetBit j = a := by
    by_contra other
    apply ne
    apply single_above c l _ m'
    intro l
    cases l with
    | zero => exact other
    | succ l => exact h _ g _ (Nat.succ_pos _)
  have pair (w : Extension T f a) (d : w ∈ above K T f a) (v : forgetBit w = a) :
      w = y ∨ w = z := by
    cases e' : extraBits w 0 with
    | false => exact Or.inl (lift_equal c l h d (v.trans p.symm) (e'.trans q.symm))
    | true => exact Or.inr (lift_equal c l h d (v.trans i.symm) (e'.trans t.symm))
  rcases pair j g j₀ with a|a <;> rcases pair k n (m'.symm.trans j₀) with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact (ne (a.trans b.symm)).elim
end
end Lens

#print axioms Lens.single_collision
