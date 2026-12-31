import Rectangles
/-! Within a compact subsemigroup meeting every minimal left ideal, take a minimal left ideal contained in an ambient one. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q r : Inside.Beta} {L M S R : Set Inside.Beta} {A : Inside.Days}

def cutsLeft (S : Set Inside.Beta) := IsClosed S ∧
  (∀ p ∈ S, ∀ q ∈ S, p+q ∈ S) ∧ (∀ L, Inside.minimalLeft L → (S ∩ L).Nonempty)

def internalLeft (S M : Set Inside.Beta) := M.Nonempty ∧ IsClosed M ∧
  ∀ p ∈ S, ∀ q ∈ M, p+q ∈ M

theorem take_internal (u : cutsLeft S) (v : Inside.minimalLeft L) :
    ∃ M ⊆ S ∩ L, internalLeft S M ∧ ∀ q ∈ M, ∀ p ∈ M, ∃ r ∈ S, r+q=p := by
  let D := {M | internalLeft S M}
  have y : S ∩ L ∈ D := ⟨u.2.2 L v,u.1.inter (Inside.left_closed v),
    fun p a q b => ⟨u.2.1 _ a _ b.1,v.1.2 p q b.2⟩⟩
  have z : ∀ C ⊆ D, IsChain (· ⊆ ·) C → C.Nonempty → ∃ M ∈ D, ∀ N ∈ C, M ⊆ N := by
    intro C b c n
    letI : Nonempty C := nonempty_coe_sort.mpr n
    have f (i : C) : internalLeft S i.val := b i.property
    have d : Directed (· ⊇ ·) (fun i : C => i.val) := by
      intro i j
      by_cases e : i.val = j.val
      · exact ⟨i,Subset.rfl,subset_of_eq e⟩
      rcases c i.property j.property e with l|l
      · exact ⟨i,Subset.rfl,l⟩
      · exact ⟨j,l,Subset.rfl⟩
    exact ⟨⋂ i : C, i.val,⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      d (fun i => (f i).1) (fun i => (f i).2.1.isCompact) (fun i => (f i).2.1),
      isClosed_iInter fun i => (f i).2.1,fun p a q w => mem_iInter.mpr fun i =>
        (f i).2.2 p a q (mem_iInter.mp w i)⟩,fun N a => iInter_subset (fun i : C => i.val) ⟨N,a⟩⟩
  obtain ⟨M,h,b,e⟩ := zorn_superset_nonempty D z _ y
  refine ⟨M,b,h,fun q a p l => ?_⟩
  have t : (· + q) '' S ∈ D := by
    refine ⟨⟨_,q,(b a).1,rfl⟩,(u.1.isCompact.image
      (Ultrafilter.continuous_add_left q)).isClosed,?_⟩
    rintro r g _ ⟨s,j,rfl⟩
    exact ⟨r+s,u.2.1 _ g _ j,add_assoc _ _ _⟩
  have r := e _ t (image_subset_iff.mpr fun r g => h.2.2 _ g _ a)
  exact (show p ∈ (· + q) '' S from r.symm ▸ l)
end
end Lens

#print axioms Lens.take_internal
