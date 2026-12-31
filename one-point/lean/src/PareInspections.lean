import InspectionCore
/-! The two kinds of inclusion minimality agree for finite plans. Every closed plan passing the finite tests contains a minimal such plan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem pare_inspections (w : IsClosed K) (h : inspections T x K K) :
    ∃ J ⊆ K, tightInspection T x J := by
  let D := {J | IsClosed J ∧ inspections T x J J}
  have g : ∀ C ⊆ D, IsChain (· ⊆ ·) C → C.Nonempty → ∃ J ∈ D, ∀ W ∈ C, J ⊆ W := by
    intro C l r b
    letI : Nonempty C := nonempty_coe_sort.mpr b
    have u : Directed (· ⊇ ·) (fun i : C => i.val) := by
      intro i j
      by_cases e : i.val = j.val
      · exact ⟨i,Subset.rfl,subset_of_eq e⟩
      rcases r i.property j.property e with q|q
      · exact ⟨i,Subset.rfl,q⟩
      · exact ⟨j,q,Subset.rfl⟩
    let J := ⋂ i : C, i.val
    have t (i : C) : J ⊆ i.val := iInter_subset (fun i : C => i.val) i
    refine ⟨J,⟨isClosed_iInter (fun i => (l i.property).1),?_⟩,fun W s => t ⟨W,s⟩⟩
    intro F k f V o a
    have d : ∃ i : C, i.val ⊆ V := by
      by_contra! e
      let H := fun i : C => i.val ∩ Vᶜ
      have v : Directed (· ⊇ ·) H := by
        intro i j
        obtain ⟨n,y,z⟩ := u i j
        exact ⟨n,inter_subset_inter y Subset.rfl,inter_subset_inter z Subset.rfl⟩
      have q (i : C) : IsClosed (H i) := (l i.property).1.inter o.isClosed_compl
      obtain ⟨z,j⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed H v
        (fun i => not_subset.mp (e i)) (fun i => (q i).isCompact) q
      exact (mem_iInter.mp j (Classical.arbitrary C)).2
        (a (mem_iInter.mpr fun i => (mem_iInter.mp j i).1))
    obtain ⟨i,p⟩ := d
    exact (l i.property).2 _ (k.trans (t i)) f V o p
  obtain ⟨J,a,u,d⟩ := zorn_superset_nonempty D g K ⟨w,h⟩
  exact ⟨J,u,a.1,a.2,fun F s e p => d F ⟨e,p⟩ s⟩

theorem finite_twins (c : Continuous T) (b : K.Finite) :
    inspections T x K K ↔ Chorus.carries T x K := by
  refine ⟨fun h => ?_,fun g => finite_parties c fun _ b => exact_land c g b⟩
  exact (finite_landing c b).mpr ((inspection_test c b.isClosed).mp h)

theorem finite_tight (c : Continuous T) (b : K.Finite) :
    tightInspection T x K ↔ irredundant T x K := by
  constructor
  · rintro ⟨_,h,v⟩
    exact ⟨(finite_twins c b).mp h,fun J a z => v _ a z.1
      ((finite_twins c (b.subset a)).mpr z)⟩
  rintro ⟨h,d⟩
  exact ⟨h.1,(finite_twins c b).mpr h,fun J a _ z => d _ a
    ((finite_twins c (b.subset a)).mp z)⟩
end
end Lens

#print axioms Lens.pare_inspections
#print axioms Lens.finite_twins
#print axioms Lens.finite_tight
