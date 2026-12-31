import AvoidListed
import EveryView
/-! At a minimal pair in the trace a marked companion can arrive exactly there, using a common limit of times. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {T : X → X} {S : Y → Y} {x a : X} {y b : Y} {U V K : Set X} {W : Set Y}
variable {R D : Set (X × Y)} {p : Inside.Beta} {n : ℕ}

theorem pair_as_limit (h : (a,b) ∈ pairTrace T x S y) :
    ∃ q : Inside.Beta, travel T q x = a ∧ travel S q y = b := by
  let f := fun q : Inside.Beta => (travel T q x,travel S q y)
  have u : Continuous f := ((continuous_apply x).comp (travel_cont T)).prod_mk
    ((continuous_apply y).comp (travel_cont S))
  have d : pairTrace T x S y ⊆ range f := by
    apply closure_minimal _ (isCompact_range u).isClosed
    rintro _ ⟨n,t,rfl⟩
    exact ⟨pure (⟨n,t⟩ : ℕ+),by dsimp [f];rw [travel_pure,travel_pure];rfl⟩
  obtain ⟨q,e⟩ := d h
  exact ⟨q,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem hit_mark_at_limit {L : Set Inside.Beta} (c : Continuous T) (h : Chorus.carries T x K)
    (l : Inside.minimalLeft L) (w : p ∈ L) (q : Inside.Beta) :
    ∃ z ∈ K, travel T (p+q) z = travel T (p+q) x := by
  obtain ⟨z,j,f,b,e⟩ := carries_escorts c h _ (travel_in T (p+q))
  refine ⟨z,j,?_⟩
  rcases lift_time b with rfl|⟨u,rfl⟩
  · exact e.symm
  obtain ⟨v,d⟩ := show p ∈ range (· + (u+p)) by rw [Inside.fill l (l.1.2 _ _ w)];exact w
  change v + (u+p) = p at d
  have r := congrArg (travel T v) e.symm
  have s : v+(u+(p+q)) = p+q := by rw [←add_assoc u,←add_assoc v,d]
  have t : travel T (v+(u+(p+q))) z = travel T (v+(u+(p+q))) x := by
    rw [travel_add c,travel_add c];exact r
  rw [s] at t
  exact t

theorem trace_with_marks (c : Continuous T) (m : Minimal T) (r : Continuous S)
    (g : Minimal S) (d : IsClosed D) (s : (x,y) ∉ D) (h : Chorus.carries T x K)
    (u : ∀ n : ℕ, ∀ z ∈ K, (T^[n] z,S^[n] y) ∈ D) : Dense (pairTrace T x S y)ᶜ := by
  apply thin_pair_trace c m r g d s
  intro L l p w _ e b f j
  obtain ⟨q,a,v⟩ := pair_as_limit j
  obtain ⟨z,i,k⟩ := hit_mark_at_limit c h l w q
  have g' := (travel_at T (p+q) z).prod_mk_nhds (travel_at S (p+q) y)
  rw [k,travel_add c,travel_add r,comp_apply,comp_apply,a,v,e,f] at g'
  exact d.mem_of_tendsto g' (eventually_of_forall fun n => u n.val z i)
end
end Lens

#print axioms Lens.pair_as_limit
#print axioms Lens.hit_mark_at_limit
#print axioms Lens.trace_with_marks
