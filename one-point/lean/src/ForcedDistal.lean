import IsolatedBadge
/-! Both requirements from the finite test fail together, even if the plan is restricted to relatively open parts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}

theorem row_meter : MetrizableSpace RowState := by
  letI : MetricSpace Dressed := metrizableSpaceMetric Dressed
  haveI : MetrizableSpace RowWord := UniformSpace.metrizableSpace
  infer_instance

theorem forced_distal :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (T : X → X) (_ : Continuous T) (_ : Minimal T) (x : X) (U K : Set X),
      IsClopen U ∧ x ∉ U ∧ K ⊆ U ∧ irredundant T x K ∧ K.Infinite ∧
      ∃ (V W : Set X) (a : X) (f : Hue → X),
        IsClopen V ∧ IsClopen W ∧ K ∩ V = {a} ∧ K ∩ W = range f ∧
        a ∉ W ∧ Continuous f ∧ Injective f ∧ ¬ meetAt T x a ∧
        ∀ g, ¬ meetAt T x (f g) ∧ T (f g) = T a := by
  obtain ⟨K,u,c⟩ := pare row_carries
  have a := separated_badges litBadge
  have w : K.Infinite := fun e => a (finite_meets rowStep_cont e c _
    (every_badge u c.1 litBadge))
  refine ⟨RowState,inferInstance,inferInstance,row_meter,rowStep,rowStep_cont,row_minimal,
    rowInit (bare seedLabel),rowLamp,K,row_lamp_open,row_dark,u.trans row_bright,c,w,
    lightCut,crowdCut,solitary,copies,light_clopen,crowd_clopen,forced_single u c.1,
    forced_crowd u c.1,?_,crowded.1,crowded.2,a,fun g =>
      ⟨separated_badges _,forget_badges _ _⟩⟩
  exact fun h => (litBadge_test litBadge).mpr rfl h.1

theorem endpoint_necessary (u : K ⊆ rowSet)
    (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K) :
    ∃ a ∈ K, ¬ meetAt rowStep (rowInit (bare seedLabel)) a ∧
      ∃ s : ℕ → RowState, Tendsto s atTop (𝓝 a) ∧
        ∀ i, s i ∈ K ∧ meetAt rowStep (rowInit (bare seedLabel)) (s i) :=
  ⟨_,every_limit u c,separated_badges blankBadge,rowInit ∘ bare ∘ pin,
    ((rowInit_cont.comp bare_cont).tendsto _).comp pins_converge,
    fun i => ⟨every_pin u c i,pin_meets i⟩⟩
end
end Lens

#print axioms Lens.row_meter
#print axioms Lens.forced_distal
#print axioms Lens.endpoint_necessary
