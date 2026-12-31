import CompareStarts
/-! Exactly which collections of unshifted starting positions identify the closure of every open target. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

def identifies (T : X → X) (J : Set X) := ∀ U V, IsOpen U → IsOpen V →
  (∀ x ∈ J, ∀ A, observes T x U A ↔ observes T x V A) → closure U = closure V

def reaches_every (T : X → X) (J : Set X) :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ J, Diary T x U ∈ central

theorem empty_query (a : Disjoint U V) (T : X → X) (x : X) :
    ¬ observes T x U (Diary T x V) := by
  intro h
  obtain ⟨i,⟨u,v⟩,_⟩ := central_multiple h (show 0 < 1 by decide)
  exact Set.disjoint_left.mp a u.2 v.2

theorem complete_comparison (h : reaches_every T J) (o : IsOpen U)
    (v : ∀ x ∈ J, ∀ A, observes T x U A → observes T x V A) :
    closure U ⊆ closure V := by
  apply closure_minimal _ isClosed_closure
  intro y b
  by_contra e
  let W := U ∩ (closure V)ᶜ
  obtain ⟨x,g,w⟩ := h W (o.inter isClosed_closure.isOpen_compl) ⟨y,b,e⟩
  have d : Disjoint V W := Set.disjoint_left.mpr (fun _ l k => k.2 (subset_closure l))
  apply empty_query d T x
  apply v x g
  have r : Diary T x W ⊆ Diary T x U := fun _ j => ⟨j.1,j.2.1⟩
  simpa only [observes,inter_eq_self_of_subset_right r] using w

theorem identifies_iff : identifies T J ↔ reaches_every T J := by
  constructor
  · intro h U o g
    by_contra! b
    have e : closure U = closure ∅ := by
      apply h _ _ o isOpen_empty
      intro x j A
      constructor
      · intro a
        exfalso
        apply b x j
        obtain ⟨Y,q,r,m,S,c,p,z,F,l,k,u⟩ := a
        exact ⟨Y,q,r,m,S,c,p,z,F,l,k,fun i f s => (u i f s).1⟩
      · intro a
        obtain ⟨i,⟨m,_⟩,_⟩ := central_multiple a (show 0 < 1 by decide)
        exact (not_mem_empty _ m.2).elim
    rw [closure_empty] at e
    obtain ⟨y,f⟩ := g
    exact not_mem_empty y (e ▸ subset_closure f)
  · intro h U V o w e
    exact Subset.antisymm (complete_comparison h o (fun x j A => (e x j A).mp))
      (complete_comparison h w (fun x j A => (e x j A).mpr))

theorem observers_plans (c : Continuous T) :
    identifies T J ↔ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ J, Chorus.found T x U := by
  rw [identifies_iff]
  constructor
  · intro h U o e
    obtain ⟨y,l⟩ := e
    obtain ⟨V,a,g,k⟩ := normal_exists_closure_subset isClosed_singleton o
      (singleton_subset_iff.mpr l)
    obtain ⟨x,v,u⟩ := h V a ⟨y,g (mem_singleton _)⟩
    obtain ⟨K,f,w⟩ := closure_required c u
    exact ⟨x,v,K,f.trans k,w⟩
  · intro h U o e
    obtain ⟨x,v,w⟩ := h U o e
    exact ⟨x,v,Chorus.enough c o w⟩

theorem dense_observers (c : Continuous T) (m : Minimal T) (d : Dense J) :
    identifies T J := fun _ _ o w => (selected_equal c m o w d).mpr

theorem one_observer (c : Continuous T)
    (h : Dense {y | Chorus.carries T x {y}}) : identifies T {x} := by
  apply (observers_plans c).mpr
  intro U o g
  obtain ⟨y,r,q⟩ := dense_iff_inter_open.mp h U o g
  exact ⟨x,mem_singleton _,{y},singleton_subset_iff.mpr r,q⟩
end
end Lens

#print axioms Lens.empty_query
#print axioms Lens.complete_comparison
#print axioms Lens.identifies_iff
#print axioms Lens.observers_plans
#print axioms Lens.dense_observers
#print axioms Lens.one_observer
