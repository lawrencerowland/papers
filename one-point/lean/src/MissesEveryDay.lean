import BlankReturn
/-! Removing one isolated distal mark leaves a closed team. It passes every finite inspection but cannot enter a fixed clopen neighbourhood even once. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}

theorem one_pin_misses (z : 0 < t) :
    ∃ i, rowStep^[t] (rowInit (bare (pin i))) ∈ lightCut := by
  obtain ⟨F,d,p,f,_,h⟩ := tiles_positive t z (Nat.lt_two_pow t)
  let g := (F (fibreLabel 0)).2.1
  obtain ⟨i,_,_,v⟩ := all_badges g litBadge p
  have r := f.colour (pin i) (fibreLabel 0) rfl
  change (F (pin i)).2.1 - g = dot i - 0 at r
  rw [sub_zero] at r
  have a := (sub_eq_iff_eq_add.mp r).trans (add_comm _ _)
  refine ⟨i,?_⟩
  change showBadge _ 0 ≠ 0
  simp only [showBadge,row_advance,Nat.add_zero,sequenceOf,h,printBadge,bare,a]
  rw [(sees _).mp v 0 p]
  exact (litBadge_test _).mpr rfl

theorem cannot_return (u : K ⊆ rowSet) (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K)
    (z : 0 < t) : ¬ MapsTo (rowStep^[t]) (K ∩ lightCutᶜ) lightCutᶜ := by
  obtain ⟨i,h⟩ := one_pin_misses z
  exact fun v => v (show rowInit (bare (pin i)) ∈ K ∩ lightCutᶜ from
    ⟨every_pin u c i,fun e => e rfl⟩) h

theorem isolated_deletion :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (T : X → X) (_ : Continuous T) (_ : Minimal T) (x : X) (U K : Set X),
      IsClopen U ∧ x ∉ U ∧ K ⊆ U ∧ irredundant T x K ∧
      ∃ a ∈ K, ¬ meetAt T x a ∧ IsClosed (K \ {a}) ∧ inspections T x K (K \ {a}) ∧
        ∃ V, IsClopen V ∧ K \ {a} ⊆ V ∧
          ∀ t : ℕ, 0 < t → ¬ MapsTo (T^[t]) (K \ {a}) V := by
  obtain ⟨K,u,c⟩ := pare row_carries
  have h := forced_single u c.1
  have v : K \ {solitary} = K ∩ lightCutᶜ := by rw [← h];ext; simp
  have w : solitary ∈ K := every_badge u c.1 litBadge
  refine ⟨RowState,inferInstance,inferInstance,row_meter,rowStep,rowStep_cont,row_minimal,
    rowInit (bare seedLabel),rowLamp,K,row_lamp_open,row_dark,u.trans row_bright,c,solitary,
    w,separated_badges _,?_⟩
  rw [v]
  exact ⟨c.1.1.inter light_clopen.compl.1,finite_still u c.1,_,light_clopen.compl,
    inter_subset_right _ _,fun _ z => cannot_return u c.1 z⟩
end
end Lens

#print axioms Lens.one_pin_misses
#print axioms Lens.cannot_return
#print axioms Lens.isolated_deletion
