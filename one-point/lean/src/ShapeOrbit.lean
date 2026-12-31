import ShapeRecurrence
/-! A minimal machine recording the actual successive compact sets of an entering plan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
variable {x a : X} {U V K : Set X} {n : ℕ} {J L : NonemptyCompacts X}

theorem orbit_subsystem (c : Continuous T)
    (v : ∀ V, IsOpen V → x ∈ V → Often fun t => T^[t] x ∈ V) :
    ∃ A, IsClosed A ∧ x ∈ A ∧ ∃ w : MapsTo T A A, Minimal (Chorus.restrict w) := by
  let Z := closure (range fun n : ℕ => T^[n] x)
  have a : MapsTo T Z Z := by
    refine MapsTo.closure ?_ c
    rintro _ ⟨t,rfl⟩
    exact ⟨t+1,iterate_succ_apply' _ _ _⟩
  obtain ⟨A,u,d,⟨y,f⟩,w,g⟩ := minimal_part c isClosed_closure a
    ⟨x,subset_closure ⟨0,rfl⟩⟩
  refine ⟨A,d,?_,w,g⟩
  by_contra b
  obtain ⟨V,o,l,j⟩ := normal_exists_closure_subset isClosed_singleton
    d.isOpen_compl (singleton_subset_iff.mpr b)
  obtain ⟨k,h⟩ := v V o (l (mem_singleton x))
  have q : Z ⊆ ⋃ i ∈ Finset.range (k+1), T^[i] ⁻¹' closure V := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun _ _ =>
      isClosed_closure.preimage (c.iterate _))
    rintro _ ⟨n,rfl⟩
    obtain ⟨t,r,s,i⟩ := h n
    refine mem_iUnion₂.mpr ⟨t-n,Finset.mem_range.mpr (by omega),?_⟩
    change T^[t-n] (T^[n] x) ∈ closure V
    rw [←iterate_add_apply,Nat.sub_add_cancel r]
    exact subset_closure i
  obtain ⟨i,_,z⟩ := mem_iUnion₂.mp (q (u f))
  exact j z (w.iterate i f)

theorem shape_machine (c : Continuous T) (o : IsOpen U) (h : leastEntry T x K U) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y)
      (S : Y → Y) (_ : Continuous S) (_ : Minimal S) (y : Y) (D : Set (X × Y)),
      IsClosed D ∧ (∀ n : ℕ, overAt D (S^[n] y) = T^[n] '' K) ∧ jointEntry T x K U S y := by
  let J : NonemptyCompacts X := ⟨⟨K,h.1.1.isCompact⟩,h.1.2.1⟩
  have f := entry_shape (J:=J) c o h
  obtain ⟨A,d,u,w,g⟩ := orbit_subsystem (send_cont c) (x:=J)
    (fun V a v => (f univ isOpen_univ (subset_univ _) V a v).weaken fun _ t => t.2)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp d.isCompact
  let y : A := ⟨J,u⟩
  let D := {z : X × A | z.1 ∈ (z.2.val : Set X)}
  refine ⟨A,inferInstance,inferInstance,Chorus.restrict w,?_,g,y,D,?_,?_,?_⟩
  · exact ((send_cont c).comp continuous_subtype_val).subtype_mk _
  · exact (mark_closed X).preimage (continuous_id.prod_map continuous_subtype_val)
  · intro n
    change (((Chorus.restrict w)^[n] y).val : Set X) = _
    rw [(Chorus.subtype_map w).iterate_right,shape_iterate]
    rfl
  intro V a b W s l
  obtain ⟨P,p,rfl⟩ := isOpen_induced_iff.mp s
  exact (f V a b P p l).weaken fun n i => ⟨i.1,by
    rw [mem_preimage,(Chorus.subtype_map w).iterate_right]
    exact i.2⟩
end
end Lens

#print axioms Lens.orbit_subsystem
#print axioms Lens.shape_machine
