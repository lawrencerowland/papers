import PointwiseTimes
/-! Bounded waits imply a simultaneous return from every pointwise limit. Preserve the given right factor. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}

theorem land_from (c : Continuous T) (h : Chorus.carries T x K) (o : IsOpen V) (l : K ⊆ V)
    (s : p ∈ envelope T) :
    ∃ n : ℕ, T^[n] ∘ p ∈ land x K (closure V) := by
  obtain ⟨m,w⟩ := h.2.2 V o l
  let D := fun n : ℕ => (fun f : X → X => T^[n] ∘ f) ⁻¹' land x K (closure V)
  have a : IsClosed (⋃ n ∈ Finset.range (m+1), D n) := isClosed_biUnion_finset
    fun n _ => (land_closed _ _ isClosed_closure).preimage (after_cont (c.iterate _))
  have u : envelope T ⊆ ⋃ n ∈ Finset.range (m+1), D n := by
    apply closure_minimal _ a
    rintro _ ⟨t,rfl⟩
    obtain ⟨r,b,d,_,e,g⟩ := w t
    refine mem_iUnion₂.mpr ⟨r-t,Finset.mem_range.mpr (by omega),?_⟩
    change T^[r-t] ∘ T^[t] ∈ land x K (closure V)
    rw [←iterate_add,Nat.sub_add_cancel b]
    exact land_in _ _ subset_closure ⟨e,fun _ a => g _ a⟩
  obtain ⟨n,_,r⟩ := mem_iUnion₂.mp (u s)
  exact ⟨n,r⟩

theorem sealed_target [CompactSpace X] [T2Space X] (h : IsClosed K) {z : X}
    (w : ∀ V, IsOpen V → K ⊆ V → z ∈ closure V) : z ∈ K := by
  by_contra e
  obtain ⟨V,o,u,l⟩ := normal_exists_closure_subset h isOpen_compl_singleton
    (show K ⊆ ({z} : Set X)ᶜ from fun y a b => e ((mem_singleton_iff.mp b) ▸ a))
  exact l (w _ o u) (mem_singleton _)

theorem exact_land [CompactSpace X] [T2Space X] (c : Continuous T) (h : Chorus.carries T x K)
    (s : p ∈ envelope T) :
    ∃ q ∈ envelope T, q ∘ p ∈ land x K K := by
  let I := {V : Set X // IsOpen V ∧ K ⊆ V}
  let D (i : I) := (fun q : X → X => q ∘ p) ⁻¹' land x K (closure i.val)
  have a (i) : IsClosed (D i) :=
    (land_closed _ _ isClosed_closure).preimage (before_cont p)
  have w (F : Finset I) : (envelope T ∩ ⋂ i ∈ F, D i).Nonempty := by
    let V := ⋂ i ∈ F, (i : I).val
    have o : IsOpen V := isOpen_biInter_finset fun i _ => i.property.1
    have u : K ⊆ V := fun _ b => mem_iInter₂.mpr fun i _ => i.property.2 b
    obtain ⟨n,l⟩ := land_from c h o u s
    refine ⟨_,time_in T n,mem_iInter₂.mpr fun i r => ?_⟩
    exact land_in _ _ (closure_mono (iInter₂_subset i r)) l
  obtain ⟨q,v,g⟩ := (envelope_compact T).inter_iInter_nonempty D a w
  have e (V) (o : IsOpen V) (d : K ⊆ V) : q ∘ p ∈ land x K (closure V) :=
    mem_iInter.mp g ⟨V,o,d⟩
  exact ⟨q,v,sealed_target h.1 (fun V o d => (e V o d).1),
    fun _ b => sealed_target h.1 (fun V o d => (e V o d).2 b)⟩
end
end Lens

#print axioms Lens.land_from
#print axioms Lens.sealed_target
#print axioms Lens.exact_land
