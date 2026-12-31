import PowerFibre
/-! Intersecting a directed family of comparison sets retains the property. Every successful comparison has an inclusion-minimal subcomparison. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {T : X → X} {x y z : X}
variable {K V U : Set X} {n m k t : ℕ}

def irredundant (T : X → X) (x : X) (K : Set X) : Prop :=
  Chorus.carries T x K ∧ ∀ J ⊆ K, Chorus.carries T x J → J = K

theorem directed_carries [CompactSpace X] {ι : Type} [Nonempty ι] {F : ι → Set X}
    (u : Directed (· ⊇ ·) F) (v : ∀ i, Chorus.carries T x (F i)) :
    Chorus.carries T x (⋂ i, F i) := by
  refine ⟨isClosed_iInter (fun i => (v i).1),
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F u
      (fun i => (v i).2.1) (fun i => (v i).1.isCompact) (fun i => (v i).1),fun V o h => ?_⟩
  have some : ∃ i, F i ⊆ V := by
    by_contra! e
    let D (i) := F i ∩ Vᶜ
    have a : Directed (· ⊇ ·) D := by
      intro i j
      obtain ⟨k,b,c⟩ := u i j
      exact ⟨k,inter_subset_inter b Subset.rfl,inter_subset_inter c Subset.rfl⟩
    have b (i) : (D i).Nonempty := by
      obtain ⟨y,w,g⟩ := not_subset.mp (e i)
      exact ⟨y,w,g⟩
    have c (i) : IsClosed (D i) := (v i).1.inter o.isClosed_compl
    obtain ⟨y,g⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D a b
      (fun i => (c i).isCompact) c
    exact (mem_iInter.mp g (Classical.arbitrary ι)).2
      (h (mem_iInter.mpr fun i => (mem_iInter.mp g i).1))
  obtain ⟨i,p⟩ := some
  apply ((v i).2.2 V o p).weaken
  exact fun _ g => ⟨g.1,g.2.1,fun _ b => g.2.2 _ (mem_iInter.mp b i)⟩

theorem pare [CompactSpace X] (h : Chorus.carries T x K) :
    ∃ J ⊆ K, irredundant T x J := by
  let S := {J | Chorus.carries T x J}
  have L : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ J ∈ S, ∀ D ∈ C, J ⊆ D := by
    intro C a b n
    haveI : Nonempty C := nonempty_coe_sort.mpr n
    let F : C → Set X := fun i => i.val
    have u : Directed (· ⊇ ·) F := by
      intro i j
      by_cases e : i.val = j.val
      · exact ⟨i,Subset.rfl,subset_of_eq e⟩
      rcases b i.property j.property e with q|q
      · exact ⟨i,Subset.rfl,q⟩
      · exact ⟨j,q,Subset.rfl⟩
    exact ⟨_,directed_carries u (fun i => a i.property),fun D b => iInter_subset F ⟨D,b⟩⟩
  obtain ⟨J,v,g,e⟩ := zorn_superset_nonempty S L K h
  exact ⟨J,g,v,fun D s w => e D w s⟩

theorem prune (c : Continuous T) (h : Chorus.carries T x K) (f : IsClosed U)
    (b : x ∈ U) {d : ℕ} (p : 0 < d) (a : ∀ t, d ∣ t → MapsTo T^[t] U U) :
    Chorus.carries T x (K ∩ U) := by
  have m (V : Set X) (o : IsOpen V) (u : K ∩ U ⊆ V) :
      Often (fun t => t ∈ Chorus.move T x (K ∩ U) V) := by
    have e : K ⊆ V ∪ Uᶜ := fun y g => or_iff_not_imp_right.mpr
      (fun l => u ⟨g,not_not.mp l⟩)
    apply (Chorus.multiples c h (o.union f.isOpen_compl) e p).weaken
    rintro t ⟨i,l,z,w⟩
    exact ⟨l,z.resolve_right (fun q => q (a t i b)),
      fun _ j => (w _ j.1).resolve_right (fun q => q (a t i j.2))⟩
  refine ⟨h.1.inter f,?_,m⟩
  by_contra v
  obtain ⟨t,_,_,z,_⟩ := (m ∅ isOpen_empty (fun y k => (v ⟨y,k⟩).elim)).late 0
  exact z

end
end Lens

#print axioms Lens.directed_carries
#print axioms Lens.pare
#print axioms Lens.prune
