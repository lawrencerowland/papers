import DistalPart
/-! Every finite budget passes unchanged through a proximal factor, for any restriction whatever. A compact plan with finite projection can always be reduced to a finite plan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}

theorem all_costs (a : Continuous f) (v : Surjective f) (w : Semiconj f T S) :
    Chorus.found T x (f ⁻¹' L) ↔ Chorus.found S (f x) L := by
  constructor
  · rintro ⟨K,u,e⟩
    exact ⟨_,image_subset_iff.mpr u,Chorus.down a w e⟩
  · rintro ⟨K,u,e⟩
    exact ⟨_,preimage_mono u,Chorus.up a w v e⟩

theorem within_budget {y : Fin (n+1) → Y} (e : f '' K ⊆ range y) (b : InjOn f K)
    (h : Chorus.carries T x K) (w : K ⊆ U) : finiteTest T x U n := by
  obtain ⟨z,g⟩ := h.2.1
  let u (i : Fin (n+1)) := if v : y i ∈ f '' K then v.choose else z
  have s : range u = K := by
    ext r
    constructor
    · rintro ⟨i,rfl⟩
      dsimp only [u]
      split
      · rename_i v
        exact v.choose_spec.1
      · exact g
    intro a
    obtain ⟨i,l⟩ := e (mem_image_of_mem f a)
    have t : y i ∈ f '' K := ⟨_,a,l.symm⟩
    refine ⟨i,?_⟩
    dsimp only [u]
    rw [dif_pos t]
    exact b t.choose_spec.1 a (t.choose_spec.2.trans l)
  exact ⟨u,s ▸ w,s ▸ h⟩

theorem finite_costs (c : Continuous T) (a : Continuous f) (v : Surjective f)
    (w : Semiconj f T S) (b : proximalFibres T f) (x : X) (L : Set Y) (n : ℕ) :
    finiteTest T x (f ⁻¹' L) n ↔ finiteTest S (f x) L n := by
  constructor
  · rintro ⟨y,e,d⟩
    refine ⟨f ∘ y,?_,?_⟩
    · rw [range_comp]
      exact image_subset_iff.mpr e
    · rw [range_comp]
      exact Chorus.down a w d
  rintro ⟨y,e,d⟩
  obtain ⟨K,j,l⟩ := pare (Chorus.up a w v d)
  have r := image_subset_iff.mpr j
  exact within_budget r (finite_marks_survive c l b ((finite_range _).subset r))
    l.1 (j.trans (preimage_mono e))

theorem finite_lift (c : Continuous T) (a : Continuous f) (v : Surjective f)
    (w : Semiconj f T S) (b : proximalFibres T f) (e : L.Finite)
    (h : irredundant S (f x) L) :
    ∃ K, irredundant T x K ∧ BijOn f K L := by
  obtain ⟨K,j,l⟩ := pare (Chorus.up a w v h.1)
  have r := image_subset_iff.mpr j
  have p := h.2 _ r (Chorus.down a w l.1)
  exact ⟨K,l,j,finite_marks_survive c l b (e.subset r),p.symm.subset⟩
end
end Lens

#print axioms Lens.all_costs
#print axioms Lens.within_budget
#print axioms Lens.finite_costs
#print axioms Lens.finite_lift
