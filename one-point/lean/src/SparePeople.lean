import NoSmallChange
/-! The hypothesis of minimality of the plan cannot be dropped. The whole space loses entry after one deletion, although in an infinite minimal machine the minimal plans all survive. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
variable {x a : X} {U V K : Set X} {n : ℕ} {J L : NonemptyCompacts X}

theorem full_team (T : X → X) (x : X) :
    Chorus.carries T x univ ∧ approaches T univ univ := by
  refine ⟨⟨isClosed_univ,⟨x,mem_univ _⟩,?_⟩,?_⟩
  · intro V _ v
    exact ⟨1,fun i => ⟨i+1,by omega,by omega,by omega,v (mem_univ _),fun _ _ => v (mem_univ _)⟩⟩
  exact fun _ _ v => ⟨0,fun _ l => ⟨v l,l⟩⟩

theorem spare_loss [Infinite X] (c : Continuous T) (m : Minimal T) (x a : X) :
    Chorus.carries T x univ ∧ approaches T univ univ ∧
    ¬ approaches T univ {a}ᶜ ∧
    (∀ K, leastEntry T x K univ ↔ leastEntry T x K {a}ᶜ) := by
  refine ⟨(full_team T x).1,(full_team T x).2,?_,?_⟩
  · intro e
    obtain ⟨n,f⟩ := e univ isOpen_univ Subset.rfl
    have p : ∃ b, T^[n] b = a := by
      cases n with
      | zero => exact ⟨a,rfl⟩
      | succ n =>
        obtain ⟨b,_,s⟩ := power_onto c m (Nat.succ_pos _) (power_start T a (n+1))
        exact ⟨b,s⟩
    obtain ⟨b,k⟩ := p
    exact (f (mem_univ b)).2 k
  intro K
  apply same_minimal c m isOpen_univ isClosed_singleton.isOpen_compl
  · exact (Set.countable_singleton a).mono (fun _ b => not_not.mp b.2)
  exact Set.countable_empty.mono (fun _ w => (w.2 (mem_univ _)).elim)

theorem natural_hollow [Infinite X] (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (h : leastEntry T x K U) : Dense Kᶜ := by
  by_cases b : x ∈ K
  · have l := h.2.2 _ (singleton_subset_iff.mpr b) (carries_self c m x)
      (enters_here m o (entry_on_edge c h b))
    rw [←l]
    exact no_lone_point m x
  exact (hollow_entry c m o h b).1

theorem irredundant_hollow [Infinite X] (c : Continuous T) (m : Minimal T)
    (h : irredundant T x K) : Dense Kᶜ :=
  natural_hollow c m isOpen_univ ⟨h.1,
    fun _ _ f => ⟨0,fun _ b => ⟨f b,mem_univ _⟩⟩,fun _ s a _ => h.2 _ s a⟩
end
end Lens

#print axioms Lens.full_team
#print axioms Lens.spare_loss
#print axioms Lens.natural_hollow
#print axioms Lens.irredundant_hollow
