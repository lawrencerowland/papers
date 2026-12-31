import PositiveLimits
import FiniteInspections
/-! Passing the finite-party test inside a clopen target gives strong centrality. One ideal element works for the whole plan in the pointwise sense. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}

theorem each_landing (c : Continuous T) (h : IsClosed J) (u : J ⊆ K)
    (a : inspections T x K J) (v : Inside.minimalLeft L) :
    ∃ p ∈ L, p+p=p ∧ travel T p ∈ land x K J := by
  let D := L ∩ travel T ⁻¹' land x K J
  have d : IsClosed D := (Inside.left_closed v).inter
    ((land_closed _ _ h).preimage (travel_cont T))
  have b : D.Nonempty := by
    obtain ⟨p,s⟩ := v.1.1
    obtain ⟨f,l,e⟩ := party_correct c h a (travel_in T p)
    rcases lift_time l with rfl|⟨q,rfl⟩
    · exact ⟨p,s,e⟩
    · exact ⟨q+p,v.1.2 q p s,by rw [mem_preimage,travel_add c];exact e⟩
  have r : ∀ p ∈ D, ∀ q ∈ D, p+q ∈ D := by
    rintro p ⟨_,_,g⟩ q ⟨j,m,t⟩
    refine ⟨v.1.2 _ _ j,?_⟩
    rw [mem_preimage,travel_add c]
    exact ⟨g (u m),fun _ y => g (u (t y))⟩
  obtain ⟨e,g,l⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left D b d.isCompact r
  exact ⟨e,g.1,l,g.2⟩

theorem inspected_strong (c : Continuous T) (o : IsClopen U) (h : IsClosed J)
    (l : J ⊆ U) (a : inspections T x J J) :
    Inside.Strong (positiveDates (Diary T x U)) := by
  intro L g
  obtain ⟨p,b,e,s⟩ := each_landing c h Subset.rfl a g
  exact ⟨p,b,e,(travel_days o).mpr (l s.1)⟩

theorem same_right (a : Inside.minimalLeft L) (b : p ∈ L) (e : p+p=p)
    (g : q ∈ range (fun r : Inside.Beta => p+r)) (v : q+q=q) :
    q+p=p := by
  obtain ⟨r,rfl⟩ := g
  obtain ⟨s,d⟩ := Inside.RightSide.factor a b e r
  calc
    p+r+p = p+r+(p+r+s) := congrArg (fun t => p+r+t) d.symm
    _ = p+r+s := by rw [←add_assoc (p+r),v]
    _ = p := d
end
end Lens

#print axioms Lens.each_landing
#print axioms Lens.inspected_strong
#print axioms Lens.same_right
