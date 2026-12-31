import CountablePlan
import OneCollision
/-! An exactly countable irredundant plan inside a clopen target of a minimal compact metric machine. All marks are proximal to the start and exactly one pair fails to be distal. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter


theorem countable_twins :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (T : X → X) (U K : Set X) (x : X), Continuous T ∧ Minimal T ∧ IsClopen U ∧ x ∉ U ∧
      K ⊆ U ∧ irredundant T x K ∧ K.Countable ∧ K.Infinite ∧
      (∀ y ∈ K, meetAt T x y) ∧ oneCollision T K := by
  letI : Layout := ⟨fun _ _ => 0⟩
  obtain ⟨x,b,K,l,v,w,d⟩ := countable_plan
  obtain ⟨a,f,h,s⟩ := splitting_bit v.1.1.isCompact d
  obtain ⟨g,r⟩ := lone_hit b l v s.1
  obtain ⟨A,rfl⟩ := b
  have e := (compact_pair_test l v.1).mp v
  have q := single_collision continuous_next tape_minimal h s g r v e.2
  have u := lift_minimal continuous_next tape_minimal h s g r v
  have z : (above K nextBit f a).Infinite := by
    apply (twins_not_finite (go_cont continuous_next f a) u _).1
    obtain ⟨y,b,z,c,m,n,_⟩ := q
    exact ⟨y,b,z,c,m,n⟩
  refine ⟨Extension nextBit f a,inferInstance,inferInstance,inferInstance,
    go continuous_next f a,forgetBit ⁻¹' torch,above K nextBit f a,regularLift f r,
    go_cont _ _ _,extra_minimal continuous_next tape_minimal h,torch_clopen.preimage forgetBit_cont,
    light_off A,fun _ u => l u,u,lift_countable continuous_next h g w,z,?_,q⟩
  exact fun y b => (lift_meet continuous_next h (g _ s.1)).mpr (e.1 _ b)
end
end Lens

#print axioms Lens.countable_twins
