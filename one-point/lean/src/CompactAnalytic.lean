import CompactNames
/-! The unrestricted entry condition is analytic for any continuous machine and any jointly open family, without minimality. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Chorus
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [PolishSpace X]
variable {T : X → X} {v : P → X} {O : P → Set X} {U : Set X} {x : X} {n m : ℕ}
variable [CompactSpace X] {K : Set X} {G : Set (P × X)}


theorem compact_basis (T : X → X) (K U : Set X) (d : IsCompact K) :
    approaches T K U ↔ ∀ s : Finset (countableBasis X), K ⊆ basicUnion s →
      ∃ t, MapsTo T^[t] K (basicUnion s ∩ U) := by
  refine ⟨fun h s => h _ (basic_open s),fun h V o b => ?_⟩
  obtain ⟨s,e,j⟩ := inside_union d o b
  obtain ⟨t,l⟩ := h _ e
  exact ⟨t,fun _ m => ⟨j (l m).1,(l m).2⟩⟩

theorem approach_borel (c : Continuous T) (o : IsOpen {b : P × X | b.2 ∈ O b.1})
    [MeasurableSpace (P × (ℕ → X))] [BorelSpace (P × (ℕ → X))] :
    MeasurableSet {b : P × (ℕ → X) | approaches T (closure (range b.2)) (O b.1)} := by
  simp only [compact_basis _ _ _ isClosed_closure.isCompact]
  refine bAll fun s => bImp ?_ (bEx fun t => ?_)
  · exact kept_borel ((basic_open s).preimage (continuous_snd (X:=P)))
  have g := c.iterate t
  exact kept_borel (((basic_open s).preimage (g.comp continuous_snd)).inter
    (o.preimage (continuous_fst.prod_mk (g.comp continuous_snd))))

theorem compact_analytic (c : Continuous T) (o : IsOpen {b : P × X | b.2 ∈ O b.1})
    (d : Continuous v) : AnalyticSet {p | compactEntry T (v p) (O p)} := by
  letI : MetricSpace X := metrizableSpaceMetric _
  letI : MeasurableSpace (P × (ℕ → X)) := borel _
  letI : BorelSpace (P × (ℕ → X)) := ⟨rfl⟩
  let G := fun _ : P => T
  have a : continuousFamily G := c.comp continuous_snd
  let F := {b : P × (ℕ → X) | approaches T (closure (range b.2)) (O b.1)}
  have e : {p | compactEntry T (v p) (O p)} = Prod.fst '' (recordSets G v ∩ F) := by
    ext p
    rw [mem_setOf_eq,compact_entry_iff c]
    constructor
    · rintro ⟨K,h,b⟩
      obtain ⟨y,rfl⟩ := enumerate h.1 h.2.1
      exact ⟨(p,y),⟨h,b⟩,rfl⟩
    rintro ⟨⟨q,y⟩,⟨h,b⟩,rfl⟩
    exact ⟨_,h,b⟩
  rw [e]
  exact (analytic_meet (all_recorded a d) (approach_borel c o).analyticSet).image_of_continuous
    continuous_fst
end
end Lens

#print axioms Lens.compact_basis
#print axioms Lens.approach_borel
#print axioms Lens.compact_analytic
