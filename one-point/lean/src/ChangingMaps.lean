import ReadingLists
/-! The original map as well as the starting position can depend on the input. One analytic family of lists records all the possible comparison sets. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}

def continuousFamily (T : P → X → X) := Continuous (fun p : P × X => T p.1 p.2)
def recordSets (T : P → X → X) (v : P → X) :=
  {p : P × (ℕ → X) | Chorus.carries (T p.1) (v p.1) (closure (range p.2))}

theorem evolve {Z : Type} [TopologicalSpace Z] {p : Z → P} {x : Z → X}
    (r : continuousFamily T) (a : Continuous p) (b : Continuous x) (t : ℕ) :
    Continuous (fun z => (T (p z))^[t] (x z)) := by
  induction t with
  | zero => exact b
  | succ t ih =>
      simp only [iterate_succ_apply']
      exact Continuous.comp r (a.prod_mk ih)

theorem at_setting (r : continuousFamily T) (q : P) : Continuous (T q) :=
  (show Continuous (fun p : P × X => T p.1 p.2) from r).comp
    ((continuous_const (y:=q)).prod_mk (continuous_id : Continuous (id : X → X)))

theorem all_recorded [CompactSpace X] [PolishSpace X] [PolishSpace P]
    (r : continuousFamily T) (a : Continuous v) :
    AnalyticSet (recordSets T v) := by
  letI : MeasurableSpace (P × (ℕ → X)) := borel _
  letI : BorelSpace (P × (ℕ → X)) := ⟨rfl⟩
  apply MeasurableSet.analyticSet
  have e (i) : Continuous (fun p : P × (ℕ → X) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have b (n) (f : P × (ℕ → X) → X) (g : Continuous f) :
      MeasurableSet {p | nearList n p.2 (f p)} := by
    unfold nearList
    exact bEx fun j => (isOpen_lt (g.dist (e j)) continuous_const).measurableSet
  simp only [recordSets,same_time (at_setting r _),returnsTogether]
  refine bAll fun n => bOften fun t => bAnd (MeasurableSet.const _) (bAnd ?_ ?_)
  · exact b _ _ (evolve r continuous_fst (a.comp continuous_fst) t)
  · exact bAll fun i => b _ _ (evolve r continuous_fst (e i) t)
end
end Lens

#print axioms Lens.evolve
#print axioms Lens.at_setting
#print axioms Lens.all_recorded
