import ListCarrier
/-! All the conditions on a proposed countable list of comparison points are Borel, with the desired colours and starting point as parameters. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable [MetricSpace X] {T : X → X} {L : Set X} {c : X → Hue} {x : X} {y : ℕ → X} {u : P → X}

def listCode (T : X → X) (L : Set X) (c : X → Hue) (u : P → X) :=
  {p : (P × Album) × (ℕ → X) |
    (∀ i, p.2 i ∈ L) ∧ (∀ i n, ∃ j, take n (p.1.2 j) = take n (c (p.2 i))) ∧
    returnsTogether T (u p.1.1) p.2}

theorem measurableList (v : Continuous T) (w : IsClosed L) (d : Continuous c) (a : Continuous u)
    [MeasurableSpace ((P × Album) × (ℕ → X))] [BorelSpace ((P × Album) × (ℕ → X))] :
    MeasurableSet (listCode T L c u) := by
  have e (i) : Continuous (fun p : (P × Album) × (ℕ → X) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have l (j) : Continuous (fun p : (P × Album) × (ℕ → X) => p.1.2 j) :=
    (continuous_apply j).comp continuous_fst.snd
  have b (n) (f : (P × Album) × (ℕ → X) → X) (g : Continuous f) :
      MeasurableSet {p | nearList n p.2 (f p)} := by
    unfold nearList
    exact bEx fun j => (isOpen_lt (g.dist (e j)) continuous_const).measurableSet
  unfold listCode returnsTogether
  refine bAnd (bAll fun i => (w.preimage (e i)).measurableSet) (bAnd ?_ ?_)
  · exact bAll fun i => bAll fun n => bEx fun j => (isClosed_eq
      ((take_cont n).comp (l j)) ((take_cont n).comp (d.comp (e i)))).measurableSet
  · refine bAll fun n => bOften fun t => bAnd (MeasurableSet.const _) (bAnd ?_ ?_)
    · exact b _ _ ((v.iterate t).comp (a.comp continuous_fst.fst))
    · exact bAll fun i => b _ _ ((v.iterate t).comp (e i))

def available {Y : Type} [TopologicalSpace Y] (T : Y → Y) (L : Set Y) (c : Y → Hue)
    (x : Y) (D : Shade) :=
  ∃ K ⊆ L, Chorus.carries T x K ∧ c '' K ⊆ D

theorem lists_all [CompactSpace X] [SecondCountableTopology X]
    (v : Continuous T) (w : IsClosed L) (d : Continuous c) (u : P → X) :
    {p : P × Album | available T L c (u p.1) (spanOf p.2)} = Prod.fst '' listCode T L c u := by
  ext p
  constructor
  · rintro ⟨K,b,j,f⟩
    obtain ⟨y,rfl⟩ := enumerate j.1 j.2.1
    refine ⟨(p,y),⟨fun i => b (subset_closure (mem_range_self _)),fun i => ?_,(same_time v).mp j⟩,rfl⟩
    exact digits_iff.mp (f (mem_image_of_mem _ (subset_closure (mem_range_self _))))
  · rintro ⟨⟨p,y⟩,⟨a,b,g⟩,rfl⟩
    refine ⟨_,closure_minimal (range_subset_iff.mpr a) w,(same_time v).mpr g,?_⟩
    refine image_subset_iff.mpr (closure_minimal (range_subset_iff.mpr ?_)
      (isClosed_closure.preimage d))
    exact fun i => digits_iff.mpr (b i)

theorem analytic_lists [CompactSpace X] [PolishSpace X] [PolishSpace P]
    (v : Continuous T) (w : IsClosed L) (d : Continuous c) (a : Continuous u) :
    AnalyticSet {p : P × Album | available T L c (u p.1) (spanOf p.2)} := by
  letI : MeasurableSpace ((P × Album) × (ℕ → X)) := borel _
  letI : BorelSpace ((P × Album) × (ℕ → X)) := ⟨rfl⟩
  rw [lists_all v w d]
  exact (measurableList v w d a).analyticSet.image_of_continuous continuous_fst
end
end Lens

#print axioms Lens.measurableList
#print axioms Lens.lists_all
#print axioms Lens.analytic_lists
