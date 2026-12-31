import EntryRules
/-! A finite set of pairwise distal marks cannot keep returning close to itself inside a closed region which misses one of its marks. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus

theorem finite_permutation (r : K.Finite) (g : MapsTo p K K) (u : InjOn p K) :
    K ⊆ p '' K := by
  letI : Finite K := r
  let v : K → K := fun z => ⟨_,g z.property⟩
  have i : Injective v := fun _ _ e => Subtype.ext (u (Subtype.property _) (Subtype.property _)
    (congrArg Subtype.val e))
  intro y a
  obtain ⟨z,e⟩ := Finite.injective_iff_surjective.mp i ⟨y,a⟩
  exact ⟨_,z.property,congrArg Subtype.val e⟩

theorem closed_entry (T : X → X) (v : IsClosed U) (r : K.Finite)
    (u : separateOn T K) (h : approaches T K U) : K ⊆ U := by
  intro x b
  let D (i : neighbourhoods K) := land x K (closure i.val ∩ U)
  have a (i) : IsClosed (D i) := land_closed _ _ (isClosed_closure.inter v)
  have w (F : Finset (neighbourhoods K)) : (envelope T ∩ ⋂ i ∈ F, D i).Nonempty := by
    let V := ⋂ i ∈ F, i.val
    have o : IsOpen V := isOpen_biInter_finset fun i _ => i.property.1
    have g : K ⊆ V := fun _ d => mem_iInter₂.mpr fun i _ => i.property.2 d
    obtain ⟨t,e⟩ := h V o g
    refine ⟨_,time_in T t,mem_iInter₂.mpr fun i j => ?_⟩
    exact land_in _ _ (inter_subset_inter ((iInter₂_subset i j).trans subset_closure)
      Subset.rfl) ⟨e b,e⟩
  obtain ⟨p,d,e⟩ := (envelope_compact T).inter_iInter_nonempty D a w
  have f : MapsTo p K K := by
    intro y l
    exact sealed_target r.isClosed fun V o g => ((mem_iInter.mp e ⟨V,o,g⟩).2 l).1
  obtain ⟨z,k,t⟩ := finite_permutation r f (u _ d) b
  rw [← t]
  exact ((mem_iInter.mp e ⟨univ,isOpen_univ,subset_univ _⟩).2 k).2

theorem missing_window (T : X → X) (v : IsClosed U) (r : K.Finite)
    (u : separateOn T K) (h : ¬ K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ t : ℕ, ¬MapsTo T^[t] K (V ∩ U) := by
  by_contra! w
  exact h (closed_entry T v r u w)
end
end Lens

#print axioms Lens.finite_permutation
#print axioms Lens.closed_entry
#print axioms Lens.missing_window
