import MinimalContacts
import MinimalEntry
/-! If a second machine can return on the same days as a least entering plan, its section contains the whole plan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {T : X → X} {S : Y → Y} {x a : X} {y b : Y} {U V K : Set X} {W : Set Y}
variable {R D : Set (X × Y)} {p : Inside.Beta} {n : ℕ}

def jointEntry (T : X → X) (x : X) (K U : Set X) (S : Y → Y) (y : Y) :=
  ∀ V, IsOpen V → K ⊆ V → ∀ W, IsOpen W → y ∈ W →
    Often fun t => t ∈ Chorus.move T x K (V ∩ U) ∧ S^[t] y ∈ W

theorem joint_section (c : Continuous T) (r : Continuous S) (h : leastEntry T x K U)
    (j : jointEntry T x K U S y) : K ⊆ overAt (pairTrace T x S y) y := by
  let A := pairTrace T x S y
  let J := K ∩ overAt A y
  have d : IsClosed A := isClosed_closure
  have l : IsClosed J := h.1.1.inter (d.preimage (continuous_id.prod_mk continuous_const))
  have e : ∀ V, IsOpen V → J ⊆ V →
      Often fun t => t ∈ Chorus.move T x J (V ∩ U) := by
    intro V o u
    have b : K ⊆ V ∪ (overAt A y)ᶜ :=
      fun _ v => or_iff_not_imp_right.mpr fun w => u ⟨v,not_not.mp w⟩
    have z : IsClosed (overAt A y) := d.preimage (continuous_id.prod_mk continuous_const)
    obtain ⟨P,p,f,g⟩ := normal_exists_closure_subset h.1.1 (o.union z.isOpen_compl) b
    have a : overAt A y ⊆ V ∪ (closure P)ᶜ := by
      intro x w
      exact or_iff_not_imp_right.mpr fun t => (g (not_not.mp t)).resolve_right (fun k => k w)
    apply (j P p f _ (open_above d (o.union isClosed_closure.isOpen_compl)) a).weaken
    rintro t ⟨⟨q,i,w⟩,v⟩
    exact ⟨q,⟨(v (pair_at T x S y q)).resolve_right (fun t => t (subset_closure i.1)),i.2⟩,
      fun _ b => ⟨(v (pair_move c r t b.2)).resolve_right
        (fun t => t (subset_closure (w _ b.1).1)),(w _ b.1).2⟩⟩
  have z : Chorus.carries T x J := by
    refine ⟨l,?_,fun V o s => (e _ o s).weaken fun t q =>
      ⟨q.1,q.2.1.1,fun _ v => (q.2.2 _ v).1⟩⟩
    by_contra a
    obtain ⟨_,_,_,v,_⟩ := (e ∅ isOpen_empty (fun _ w => (a ⟨_,w⟩).elim)).late 0
    exact v.1
  have u : approaches T J U := by
    intro V o a
    obtain ⟨t,_,_,_,w⟩ := (e V o a).late 0
    exact ⟨t,w⟩
  exact fun _ v => ((h.2.2 J (inter_subset_left _ _) z u).symm.subset v).2
end
end Lens

#print axioms Lens.joint_section
