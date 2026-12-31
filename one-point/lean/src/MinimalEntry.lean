import NarrowApproach
/-! Minimality with the additional requirement of entering through a specified set. A closed constraint cofinally satisfied by the whole team is forced on every mark. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]


def leastEntry (T : X → X) (x : X) (K U : Set X) : Prop :=
  Chorus.carries T x K ∧ approaches T K U ∧
    ∀ J ⊆ K, Chorus.carries T x J → approaches T J U → J = K

theorem pare_entry (h : Chorus.carries T x K) (a : approaches T K U) :
    ∃ J ⊆ K, leastEntry T x J U := by
  let S := {J | Chorus.carries T x J ∧ approaches T J U}
  have L : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ J ∈ S, ∀ D ∈ C, J ⊆ D := by
    intro C b e n
    haveI : Nonempty C := nonempty_coe_sort.mpr n
    let F : C → Set X := fun i => i.val
    have u : Directed (· ⊇ ·) F := by
      intro i j
      by_cases q : i.val = j.val
      · exact ⟨i,Subset.rfl,subset_of_eq q⟩
      rcases e i.property j.property q with z|z
      · exact ⟨i,Subset.rfl,z⟩
      · exact ⟨j,z,Subset.rfl⟩
    have d (i : C) := (b i.property).1
    exact ⟨_,⟨directed_carries u d,directed_entry u d (fun i => (b i.property).2)⟩,
      fun D q => iInter_subset F ⟨D,q⟩⟩
  obtain ⟨J,v,g,e⟩ := zorn_superset_nonempty S L K ⟨h,a⟩
  exact ⟨J,g,v.1,v.2,fun D s w l => e D ⟨w,l⟩ s⟩

theorem entry_forces (c : Continuous T) (d : IsClosed J) (h : leastEntry T x K U)
    (a : approaches T K (U ∩ J)) : K ⊆ J := by
  have q : Chorus.carries T x (K ∩ J) := by
    apply approach_intersection c h.1 d
    intro W o s
    obtain ⟨t,f⟩ := a _ o s
    exact ⟨t,fun _ p => ⟨(f p).1,(f p).2.2⟩⟩
  have e : approaches T (K ∩ J) U := by
    intro W o s
    have u : K ⊆ W ∪ Jᶜ := fun _ r => or_iff_not_imp_right.mpr fun j => s ⟨r,not_not.mp j⟩
    obtain ⟨t,p⟩ := a _ (o.union d.isOpen_compl) u
    exact ⟨t,fun _ r => ⟨(p r.1).1.resolve_right (fun z => z (p r.1).2.2),(p r.1).2.1⟩⟩
  exact fun _ r => ((h.2.2 _ (inter_subset_left _ _) q e).symm.subset r).2

theorem entry_excludes (c : Continuous T) (d : IsClosed J) (h : leastEntry T x K U)
    (f : ¬ K ⊆ J) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ ∀ t, ¬ MapsTo T^[t] K (W ∩ (U ∩ J)) := by
  have b : ¬ approaches T K (U ∩ J) := fun s => f (entry_forces c d h s)
  unfold approaches at b
  push_neg at b
  exact b

theorem entry_is_aligned [Layout] {x : Tape} {K U : Set Tape} (b : x ∈ alignedStarts)
    (o : IsOpen U) (h : leastEntry nextBit x K U) : K ⊆ alignedStarts := by
  have e := h.2.2 _ (inter_subset_left _ _) (trim_cut b h.1) (trim_entry b h.1 o h.2.1)
  exact fun _ r => (e.symm.subset r).2
end
end Lens

#print axioms Lens.pare_entry
#print axioms Lens.entry_forces
#print axioms Lens.entry_excludes
#print axioms Lens.entry_is_aligned
