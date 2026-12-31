import RightTranslations
import OpenRight
/-! The closure of the idempotents of a minimal right ideal is a subsemigroup. Left multiplication by one of the idempotents takes the entire closure back into that set of idempotents. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q r : Inside.Beta} {L M S R : Set Inside.Beta} {A : Inside.Days}

def unitsIn (R : Set Inside.Beta) := {p ∈ R | p+p=p}

theorem closed_unit (w : Inside.RightSide.minimalRight R) (h : q ∈ closure (unitsIn R))
    (b : p ∈ R) : q+p=p := by
  have d : closure (unitsIn R) ⊆ {r | r+p=p} := closure_minimal
    (fun _ l => left_unit w l.1 l.2 b)
    (isClosed_eq (Ultrafilter.continuous_add_left p) continuous_const)
  exact d h

theorem absorbs_limit (w : Inside.RightSide.minimalRight R) (b : p ∈ R)
    (h : q ∈ closure (unitsIn R)) (e : p+p=p) : p+q ∈ unitsIn R := by
  refine ⟨w.1.2 p b q,?_⟩
  rw [←add_assoc,add_assoc p q p,closed_unit w h b,e]

theorem closed_units (w : Inside.RightSide.minimalRight R) :
    cutsLeft (closure (unitsIn R)) := by
  refine ⟨isClosed_closure,?_,?_⟩
  · intro p h q d
    have j : MapsTo (· + q) (unitsIn R) (unitsIn R) :=
      fun _ b => absorbs_limit w b.1 d b.2
    exact j.closure (Ultrafilter.continuous_add_left q) h
  intro M v
  obtain ⟨p,b,l,e⟩ := ideal_cross w v
  exact ⟨p,subset_closure ⟨b,e⟩,l⟩

theorem right_closed_iff :
    Inside.RightSide.hyper A ↔ throughClosed A := by
  refine ⟨?_,closed_implies_right⟩
  rintro ⟨M,w,d⟩
  refine ⟨_,closed_units w,?_⟩
  have b : closure (unitsIn M) ⊆ {q : Inside.Beta | A ∈ q} :=
    closure_minimal (fun p a => d p a.1 a.2) (ultrafilter_isClosed_basic _)
  exact fun _ h => b h
end
end Lens

#print axioms Lens.closed_unit
#print axioms Lens.absorbs_limit
#print axioms Lens.closed_units
#print axioms Lens.right_closed_iff
