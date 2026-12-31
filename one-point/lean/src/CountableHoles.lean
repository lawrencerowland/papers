import MovingMarks
/-! Removing a countable set from an open target while preserving its closure leaves every inclusion-minimal entering plan available. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
variable {x a : X} {U V K : Set X} {n : ℕ} {J L : NonemptyCompacts X}

theorem hollow_entry (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (h : leastEntry T x K U) (u : x ∉ K) :
    Dense Kᶜ ∧ ∀ V, IsOpen V → (U \ V).Countable → approaches T K V := by
  obtain ⟨Y,i,b,S,r,g,y,D,d,e,j⟩ := shape_machine c o h
  obtain ⟨k,l⟩ := copy_sections c m r g h u d e j
  refine ⟨k,?_⟩
  intro V a q P f w
  obtain ⟨n,v⟩ := h.2.1 P f w
  have s : overAt D (S^[n] y) ⊆ P ∩ U := by rw [e];exact image_subset_iff.mpr v
  obtain ⟨z,t,p⟩ := avoid_list q d l (open_above d (f.inter o)) s
  have j' : overAt D z ⊆ P ∩ V := fun x h =>
    ⟨(t h).1,by_contra fun b => p x h ⟨(t h).2,b⟩⟩
  obtain ⟨n,_,v⟩ := g y _ (open_above d (f.inter a)) ⟨z,j'⟩
  change overAt D (S^[n] y) ⊆ P ∩ V at v
  rw [e] at v
  exact ⟨n,image_subset_iff.mp v⟩

theorem entry_on_edge (c : Continuous T) (h : leastEntry T x K U) : K ⊆ closure U := by
  obtain ⟨q,p⟩ := close_entry c h.1 h.2.1
  exact (h.2.2 _ (inter_subset_left _ _) q p).symm.subset.trans (inter_subset_right _ _)

theorem enters_here (m : Minimal T) (o : IsOpen U) (w : x ∈ closure U) :
    approaches T {x} U := by
  intro P a f
  obtain ⟨n,_,v⟩ := m x _ (a.inter o) (mem_closure_iff.mp w _ a (f (mem_singleton x)))
  exact ⟨n,by rintro _ rfl;exact v⟩

theorem keep_entry (c : Continuous T) (m : Minimal T) (o : IsOpen U) (a : IsOpen V)
    (w : closure U ⊆ closure V) (q : (U \ V).Countable) (h : leastEntry T x K U) :
    approaches T K V := by
  by_cases b : x ∈ K
  · have p := entry_on_edge c h b
    have l := h.2.2 _ (singleton_subset_iff.mpr b) (carries_self c m x) (enters_here m o p)
    rw [←l]
    exact enters_here m a (w p)
  exact (hollow_entry c m o h b).2 _ a q

theorem transfer_entry (c : Continuous T) (m : Minimal T) (o : IsOpen U) (a : IsOpen V)
    (w : closure U ⊆ closure V) (q : (U \ V).Countable) (h : compactEntry T x U) :
    compactEntry T x V := by
  obtain ⟨K,s,j,f⟩ := h
  obtain ⟨J,b,g⟩ := pare_entry j f
  exact ⟨J,b.trans (s.trans w),g.1,keep_entry c m o a w q g⟩
end
end Lens

#print axioms Lens.hollow_entry
#print axioms Lens.entry_on_edge
#print axioms Lens.enters_here
#print axioms Lens.keep_entry
#print axioms Lens.transfer_entry
