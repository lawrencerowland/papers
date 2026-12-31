import CrossingSemigroup
/-! Closing a family of minimal points gives the required compact subsemigroup when the admissibility condition is stable under multiplication on those points. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q r : Inside.Beta} {L M S R : Set Inside.Beta} {A : Inside.Days}

theorem left_after (v : Inside.minimalLeft L) (q : Inside.Beta) :
    Inside.minimalLeft ((· + q) '' L) := by
  obtain ⟨s,r⟩ := v.1.1
  refine ⟨⟨⟨s+q,s,r,rfl⟩,?_⟩,?_⟩
  · rintro y _ ⟨t,b,rfl⟩
    exact ⟨y+t,v.1.2 _ _ b,add_assoc _ _ _⟩
  intro D u g
  obtain ⟨a,b⟩ := u.1
  obtain ⟨t,d,rfl⟩ := g b
  refine Subset.antisymm g ?_
  rintro _ ⟨z,i,rfl⟩
  rw [←Inside.fill v d] at i
  obtain ⟨y,rfl⟩ := i
  change y+t+q ∈ D
  rw [add_assoc]
  exact u.2 _ _ b

theorem close_minimal_members (w : IsClosed S)
    (b : ∀ L, Inside.minimalLeft L → ∃ p ∈ L, p ∈ S)
    (u : ∀ L, Inside.minimalLeft L → ∀ p ∈ L, p ∈ S → ∀ q ∈ S, p+q ∈ S) :
    ∃ M ⊆ S, cutsLeft M := by
  let D := {p : Inside.Beta | p ∈ S ∧ ∃ L, Inside.minimalLeft L ∧ p ∈ L}
  have a : closure D ⊆ S := closure_minimal (fun _ h => h.1) w
  refine ⟨closure D,a,isClosed_closure,?_,?_⟩
  · intro p h q d
    have g : MapsTo (· + q) D D := by
      rintro t ⟨f,L,v,l⟩
      exact ⟨u _ v _ l f _ (a d),_,left_after v q,mem_image_of_mem _ l⟩
    exact g.closure (Ultrafilter.continuous_add_left q) h
  intro L v
  obtain ⟨t,l,d⟩ := b L v
  exact ⟨t,subset_closure ⟨d,L,v,l⟩,l⟩
end
end Lens

#print axioms Lens.left_after
#print axioms Lens.close_minimal_members
