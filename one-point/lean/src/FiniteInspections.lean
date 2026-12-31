import PairCriterion
/-! The pointwise criterion captures exactly the tests with arbitrary finite parties. All parties aim at the entire closed plan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

def inspections (T : X → X) (x : X) (K J : Set X) :=
  ∀ F ⊆ K, F.Finite → ∀ V, IsOpen V → J ⊆ V → Often (fun n => n ∈ Chorus.move T x F V)

theorem finite_parties (c : Continuous T)
    (a : ∀ p ∈ envelope T, ∃ q ∈ envelope T, q ∘ p ∈ land x K J) :
    inspections T x K J := by
  intro F d f V o w
  have l : ∀ p ∈ envelope T, ∃ q ∈ envelope T, q ∘ p ∈ land x F V := by
    intro p u
    obtain ⟨q,g,e⟩ := a p u
    exact ⟨q,g,w e.1,fun _ h => w (e.2 (d h))⟩
  exact (bounded_correction c (land_open x f o) l).weaken
    fun _ v => ⟨v.1,v.2.1,fun _ h => v.2.2 h⟩

theorem party_limit (c : Continuous T)
    (a : inspections T x K J) (v : p ∈ envelope T)
    (f : K.Finite) (o : IsOpen V) (l : J ⊆ V) :
    ∃ n : ℕ, T^[n] ∘ p ∈ land x K (closure V) := by
  obtain ⟨m,w⟩ := a K Subset.rfl f V o l
  let D := fun n : ℕ => (fun f : X → X => T^[n] ∘ f) ⁻¹' land x K (closure V)
  have b : IsClosed (⋃ n ∈ Finset.range (m+1), D n) := isClosed_biUnion_finset
    fun n _ => (land_closed _ _ isClosed_closure).preimage (after_cont (c.iterate _))
  have u : envelope T ⊆ ⋃ n ∈ Finset.range (m+1), D n := by
    apply closure_minimal _ b
    rintro _ ⟨t,rfl⟩
    obtain ⟨r,g,d,_,e,h⟩ := w t
    refine mem_iUnion₂.mpr ⟨r-t,Finset.mem_range.mpr (by omega),?_⟩
    change T^[r-t] ∘ T^[t] ∈ land x K (closure V)
    rw [←iterate_add,Nat.sub_add_cancel g]
    exact land_in _ _ subset_closure ⟨e,fun _ s => h _ s⟩
  obtain ⟨n,_,r⟩ := mem_iUnion₂.mp (u v)
  exact ⟨n,r⟩

theorem party_correct (c : Continuous T) (h : IsClosed J)
    (a : inspections T x K J) (v : p ∈ envelope T) :
    ∃ q ∈ envelope T, q ∘ p ∈ land x K J := by
  let I := {V : Set X // IsOpen V ∧ J ⊆ V}
  let D (i : I) := (fun q : X → X => q ∘ p) ⁻¹' land x K (closure i.val)
  have b : ∀ i, IsClosed (D i) := fun _ =>
    (land_closed _ _ isClosed_closure).preimage (before_cont p)
  have w (G : Finset I) : (envelope T ∩ ⋂ i ∈ G, D i).Nonempty := by
    let V := ⋂ i ∈ G, (i : I).val
    have o : IsOpen V := isOpen_biInter_finset fun i _ => i.property.1
    have u : J ⊆ V := fun _ z => mem_iInter₂.mpr fun i _ => i.property.2 z
    let E (y : K) := (fun q : X → X => q ∘ p) ⁻¹' land x {y.val} (closure V)
    have e : ∀ y, IsClosed (E y) := fun _ =>
      (land_closed _ _ isClosed_closure).preimage (before_cont p)
    have d : ∀ S : Finset K, (envelope T ∩ ⋂ y ∈ S, E y).Nonempty := by
      intro S
      let F := Subtype.val '' (S : Set K)
      have f : F ⊆ K := by rintro _ ⟨y,_,rfl⟩;exact y.property
      obtain ⟨n,l⟩ := party_limit c (K:=F) (fun B z => a B (z.trans f))
        v (S.finite_toSet.image _) o u
      refine ⟨_,time_in T n,mem_iInter₂.mpr fun y t => ⟨l.1,?_⟩⟩
      rintro _ rfl
      exact l.2 (mem_image_of_mem _ t)
    by_cases t : K.Nonempty
    · obtain ⟨q,g,m⟩ := (envelope_compact T).inter_iInter_nonempty E e d
      obtain ⟨y,r⟩ := t
      have A : q ∘ p ∈ land x K (closure V) :=
        ⟨(mem_iInter.mp m ⟨y,r⟩).1,fun z f => (mem_iInter.mp m ⟨z,f⟩).2 (mem_singleton _)⟩
      exact ⟨q,g,mem_iInter₂.mpr fun i b => land_in _ _ (closure_mono (iInter₂_subset i b)) A⟩
    · obtain ⟨n,l⟩ := party_limit c a v (by rw [not_nonempty_iff_eq_empty.mp t];exact finite_empty) o u
      exact ⟨_,time_in _ n,mem_iInter₂.mpr fun i b =>
        land_in _ _ (closure_mono (iInter₂_subset i b)) l⟩
  obtain ⟨q,g,r⟩ := (envelope_compact T).inter_iInter_nonempty D b w
  have e (V) (o : IsOpen V) (d : J ⊆ V) : q ∘ p ∈ land x K (closure V) :=
    mem_iInter.mp r ⟨V,o,d⟩
  exact ⟨q,g,sealed_target h (fun V o d => (e V o d).1),
    fun _ b => sealed_target h (fun V o d => (e V o d).2 b)⟩

theorem inspection_test (c : Continuous T) (h : IsClosed J) :
    inspections T x K J ↔ ∀ p ∈ envelope T, ∃ q ∈ envelope T, q ∘ p ∈ land x K J :=
  ⟨fun a _ b => party_correct c h a b,finite_parties c⟩
end
end Lens

#print axioms Lens.finite_parties
#print axioms Lens.party_limit
#print axioms Lens.party_correct
#print axioms Lens.inspection_test
