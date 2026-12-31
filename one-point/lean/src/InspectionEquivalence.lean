import ClosedRight
import FromInside
/-! The right-ideal test is precisely the test with arbitrary finite groups drawn from one closed plan. For open targets, the group must enter on the inside. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem right_inspections (c : Continuous T) (o : IsClopen U) :
    Inside.RightSide.hyper (positiveDates (Diary T x U)) ↔
      ∃ K ⊆ U, IsClosed K ∧ inspections T x K K :=
  right_closed_iff.trans (closed_iff_inspections c o)

theorem open_inspections (c : Continuous T) (m : Minimal T) (o : IsOpen U) :
    Inside.RightSide.hyper (positiveDates (Diary T x U)) ↔
      ∃ K ⊆ closure U, IsClosed K ∧ inspectsFromInside T x K U :=
  right_closed_iff.trans (closed_open_test c m o)

theorem compact_marks (T : X → X) (x : X) (R : Set Inside.Beta) :
    closure (rightMarks T x R) = (fun p => travel T p x) '' closure (unitsIn R) := by
  have a : rightMarks T x R = (fun p => travel T p x) '' unitsIn R := by
    ext y
    simp only [rightMarks,mem_setOf_eq,mem_image,unitsIn,and_assoc]
  rw [a]
  have d : Continuous (fun p => travel T p x) := (continuous_apply x).comp (travel_cont T)
  exact Subset.antisymm (closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image d).isClosed) (image_closure_subset_closure_image d)

theorem return_to_actual (c : Continuous T) (w : Inside.RightSide.minimalRight R)
    (b : p ∈ R) (e : p+p=p) :
    MapsTo (travel T p) (closure (rightMarks T x R)) (rightMarks T x R) := by
  rw [compact_marks]
  rintro _ ⟨q,a,rfl⟩
  have l := absorbs_limit w b a e
  exact ⟨p+q,l.1,l.2,congrFun (travel_add c p q) x⟩

theorem actual_inspections (c : Continuous T) (w : Inside.RightSide.minimalRight R) :
    inspections T x (closure (rightMarks T x R)) (closure (rightMarks T x R)) := by
  apply ideal_inspection
  intro M v
  obtain ⟨p,b,l,e⟩ := ideal_cross w v
  exact ⟨p,l,subset_closure ⟨p,b,e,rfl⟩,fun _ u =>
    subset_closure (return_to_actual c w b e u)⟩
end
end Lens

#print axioms Lens.right_inspections
#print axioms Lens.open_inspections
#print axioms Lens.compact_marks
#print axioms Lens.return_to_actual
#print axioms Lens.actual_inspections
