import InspectionsAndPrice
/-! A finite set of values of the idempotents of one minimal right ideal is always an irredundant plan. In the open case it also enters. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem finite_right_plan (c : Continuous T) (v : Inside.RightSide.minimalRight R)
    (a : (rightMarks T x R).Finite) : irredundant T x (rightMarks T x R) := by
  have g := actual_inspections (x:=x) c v
  rw [a.isClosed.closure_eq] at g
  exact essential_by_pairs c ((finite_twins c a).mp g) (selected_near c)
    (periodic_separate c (selected_together c v))

theorem finite_right_entry (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : Inside.RightSide.minimalRight R)
    (b : ∀ p ∈ R, p+p=p → positiveDates (Diary T x U) ∈ p)
    (a : (rightMarks T x R).Finite) :
    rightMarks T x R ⊆ closure U ∧ approaches T (rightMarks T x R) U := by
  refine ⟨inside_closure (chosen_inside c m o v b),?_⟩
  refine ((finite_inside_iff (x:=x) c o a).mp ?_).2
  apply (send_test a.isClosed).mpr
  intro M t
  obtain ⟨p,d,l,e⟩ := ideal_cross v t
  refine ⟨p,l,?_⟩
  rintro y (rfl|h)
  · exact ⟨⟨p,d,e,rfl⟩,b _ d e⟩
  refine ⟨(selected_agree c v d e y h).symm ▸ h,?_⟩
  obtain ⟨q,u,g,rfl⟩ := h
  exact (visits_after c m o t l q).mp (by rw [left_unit v d e u];exact b _ u g)
end
end Lens

#print axioms Lens.finite_right_plan
#print axioms Lens.finite_right_entry
