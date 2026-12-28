import LongIntervals
open Function Set TopologicalSpace
open scoped Classical
noncomputable section
namespace FiniteSums
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {T : X → X} {S : Y → Y} {U : Z → Z} {M N : Set X} {x : X} {y : Y}

structure closedSystem (T : X → X) (M : Set X) : Prop where
  nonempty : M.Nonempty
  closed : IsClosed M
  forward : MapsTo T M M

structure minSystem (T : X → X) (M : Set X) : Prop where
  closedPart : closedSystem T M
  full : ∀ N, closedSystem T N → N ⊆ M → N = M

def lives (T : X → X) (x : X) := ∃ M, minSystem T M ∧ x ∈ M

theorem down [CompactSpace X] (L : closedSystem T M) :
    ∃ N ⊆ M, minSystem T N := by
  let V := {s | closedSystem T s}
  have step : ∀ c ⊆ V, IsChain (fun x y => x ⊆ y) c → c.Nonempty →
      ∃ N ∈ V, ∀ s ∈ c, N ⊆ s := by
    intro c hc i v
    letI : Nonempty ↥c := v.to_subtype
    let P (s : ↥c) := s.val
    have u : Directed (fun x y => x ⊇ y) P := by
      rintro ⟨s,w⟩ ⟨t,z⟩
      by_cases d : s = t
      · subst t; exact ⟨⟨s,w⟩,Subset.rfl,Subset.rfl⟩
      rcases i w z d with q | q
      · exact ⟨⟨s,w⟩,Subset.rfl,q⟩
      exact ⟨⟨t,z⟩,q,Subset.rfl⟩
    have d : ∀ s, closedSystem T (P s) := fun s => hc s.property
    refine ⟨⋂ s, P s,⟨?_,isClosed_iInter (fun s => (d s).closed),?_⟩,
      fun s w => iInter_subset P ⟨s,w⟩⟩
    · exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed P u
        (fun s => (d s).nonempty) (fun s => (d s).closed.isCompact) (fun s => (d s).closed)
    intro x h
    exact mem_iInter.mpr fun s => (d s).forward (mem_iInter.mp h s)
  obtain ⟨N,n,u,h⟩ := zorn_superset_nonempty V step M L
  exact ⟨N,u,n,h⟩

theorem minSystem.onto [CompactSpace X] [T2Space Y] {p : X → Y} {K : Set Y}
    (v : minSystem S K) (w : closedSystem T M)
    (c : Continuous p) (d : Semiconj p T S) (b : M ⊆ p ⁻¹' K) : p '' M = K := by
  refine v.full _ ⟨w.nonempty.image p,(w.closed.isCompact.image c).isClosed,?_⟩
    (image_subset_iff.mpr b)
  rintro _ ⟨x,j,rfl⟩
  exact ⟨T x,w.forward j,d x⟩

theorem minSystem.map [CompactSpace X] [T2Space Y] {p : X → Y}
    (w : minSystem T M) (c : Continuous p) (d : Semiconj p T S) :
    minSystem S (p '' M) := by
  refine ⟨⟨w.closedPart.nonempty.image p,(w.closedPart.closed.isCompact.image c).isClosed,?_⟩,?_⟩
  · rintro _ ⟨x,j,rfl⟩
    exact ⟨T x,w.closedPart.forward j,d x⟩
  intro K v z
  obtain ⟨y,b⟩ := v.nonempty
  obtain ⟨x,h,rfl⟩ := z b
  have e : M ∩ p ⁻¹' K = M := by
    apply w.full _ _ (inter_subset_left _ _)
    refine ⟨⟨x,h,b⟩,w.closedPart.closed.inter (v.closed.preimage c),fun x a => ⟨w.closedPart.forward a.1,?_⟩⟩
    change p (T x) ∈ K
    rw [d x]
    exact v.forward a.2
  exact Subset.antisymm z (image_subset_iff.mpr (e.ge.trans (inter_subset_right _ _)))

end FiniteSums

#print axioms FiniteSums.down
#print axioms FiniteSums.minSystem.onto
#print axioms FiniteSums.minSystem.map
