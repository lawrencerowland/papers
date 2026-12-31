import InspectionEquivalence
/-! The same minimal machine and the same smaller lamp witness the gap. All finite inspections pass. There is no compact plan working in that lamp. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter


theorem pin_inspections :
    finitePartyPlan rowStep baseRow smallerLamp := by
  have d := finite_still (K:=rowSet) Subset.rfl row_carries
  exact ⟨rowSet ∩ lightCutᶜ,fun _ h => ⟨row_bright h.1,h.2⟩,
    row_carries.1.inter light_clopen.compl.1,
    fun F b => d F (b.trans (inter_subset_left _ _))⟩

theorem finite_strength :
    throughClosed (positiveDates (days pinWord)) ∧ days pinWord ∉ central := by
  rw [pin_days]
  exact ⟨inspections_closed rowStep_cont small_lamp_clopen.2 pin_inspections,fails_diary⟩

theorem one_less :
    ∃ K J : Set RowState, K ⊆ rowLamp ∧ irredundant rowStep baseRow K ∧
      solitary ∈ K ∧ ¬ meetAt rowStep baseRow solitary ∧
      J = K \ {solitary} ∧ IsClosed J ∧ J ⊆ smallerLamp ∧
      inspections rowStep baseRow K J ∧
      (∀ V, IsOpen V → J ⊆ V → ∀ k, coversParties rowStep baseRow K V k) ∧
      (∀ t : ℕ, 0 < t → ¬MapsTo (rowStep^[t]) J smallerLamp) ∧
      (∀ k, failsParties rowStep J smallerLamp k) ∧
      ¬Chorus.found rowStep baseRow smallerLamp := by
  obtain ⟨K,u,c⟩ := pare row_carries
  have g : K ⊆ rowLamp := u.trans row_bright
  have d : K ∩ lightCutᶜ = K \ {solitary} := by rw [←forced_single u c.1];ext;simp
  have l : ∀ t : ℕ, 0 < t → ¬MapsTo (rowStep^[t]) (K ∩ lightCutᶜ) smallerLamp :=
    fun _ z h => cannot_return u c.1 z (fun _ a => (h a).2)
  refine ⟨K,_,g,c,every_badge u c.1 _,separated_badges _,d,
    c.1.1.inter light_clopen.compl.1,fun _ b => ⟨g b.1,b.2⟩,
    finite_still u c.1,?_,l,one_per_date l,no_other_plan⟩
  intro V o b k
  obtain ⟨_,a⟩ := many_chances u c.1 o b
  exact all_sizes a k
end
end Lens

#print axioms Lens.pin_inspections
#print axioms Lens.finite_strength
#print axioms Lens.one_less
