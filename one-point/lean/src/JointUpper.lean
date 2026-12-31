import ClosedReadings
/-! All ordinary joint questions obey the same five logical conditions and the analytic bound. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}

theorem analytic_meet [T2Space Y] {U V : Set Y} (a : AnalyticSet U) (b : AnalyticSet V) :
    AnalyticSet (U ∩ V) := by
  let g := fun i : Bool => if i then U else V
  have r : U ∩ V = ⋂ i, g i := by
    ext x
    simp [g,and_comm]
  rw [r]
  exact AnalyticSet.iInter (fun i => by cases i;exact b;exact a)

theorem unrestricted_analytic [CompactSpace Y] [PolishSpace Y] [PolishSpace X] [PolishSpace P]
    (t : Continuous T) (l : IsClosed L) (d : Continuous c) (b : Continuous v) :
    AnalyticSet {p : P × (ℕ → X) | Chorus.found T (v p.1) (colourTest L c (spread p.2))} := by
  letI : MetricSpace X := metrizableSpaceMetric X
  letI : MetricSpace Y := metrizableSpaceMetric Y
  letI : MeasurableSpace ((P × (ℕ → X)) × (ℕ → Y)) := borel _
  letI : BorelSpace ((P × (ℕ → X)) × (ℕ → Y)) := ⟨rfl⟩
  let D := {p : (P × (ℕ → X)) × (ℕ → Y) |
    ∀ i, p.2 i ∈ L ∧ c (p.2 i) ∈ spread p.1.2}
  have r : MeasurableSet D := bAll fun i => bAnd
    (l.preimage ((continuous_apply _).comp continuous_snd)).measurableSet
    (belongs_borel (d.comp ((continuous_apply _).comp continuous_snd)) continuous_fst.snd)
  let G := fun _ : P × (ℕ → X) => T
  have p : continuousFamily G := t.comp continuous_snd
  have a := analytic_meet (all_recorded p (b.comp continuous_fst)) r.analyticSet
  have e : {p : P × (ℕ → X) | Chorus.found T (v p.1) (colourTest L c (spread p.2))} =
      Prod.fst '' (recordSets G (v ∘ Prod.fst) ∩ D) := by
    ext p
    constructor
    · rintro ⟨K,g,w⟩
      obtain ⟨x,rfl⟩ := enumerate w.1 w.2.1
      exact ⟨(p,x),⟨w,fun i => g (subset_closure (mem_range_self i))⟩,rfl⟩
    · rintro ⟨⟨p,x⟩,⟨w,g⟩,rfl⟩
      exact ⟨_,closure_minimal (range_subset_iff.mpr g)
        (l.inter (isClosed_closure.preimage d)),w⟩
  rw [e]
  exact a.image_of_continuous continuous_fst

theorem bound_joint [CompactSpace Y] [PolishSpace Y] [PolishSpace X] [PolishSpace P]
    (t : Continuous T) (l : IsClopen L) (d : Continuous c) (b : Continuous v)
    (o : ∀ p, Chorus.found T (v p) L) (a : asksTogether T v (colourTest L c) S F) :
    jointLaw S F := by
  letI : MetricSpace X := metrizableSpaceMetric X
  refine ⟨?_,?_,?_,?_,fun n => ⟨?_,?_,fun p y => finite_rule a p y n⟩⟩
  · rw [show S = {p : P × (ℕ → X) | Chorus.found T (v p.1) (colourTest L c (spread p.2))} from
      Set.ext fun _ => (a _ _).1.symm]
    exact unrestricted_analytic t l.1 d b
  · intro p y h
    apply (a p y).1.mp
    rw [h,colourTest,preimage_univ,inter_univ]
    exact o p
  · intro p y z h g
    obtain ⟨K,r,w⟩ := (a p y).1.mpr g
    exact (a p z).1.mp ⟨K,fun _ u => ⟨(r u).1,h (r u).2⟩,w⟩
  · intro n m h p w
    exact ((a _ _).2 m).mp (padTuple h (((a _ _).2 n).mpr w))
  · rw [show F n = {p : P × (ℕ → X) | finiteTest T (v p.1) (colourTest L c (spread p.2)) n}
      from Set.ext fun _ => ((a _ _).2 n).symm]
    exact tuples_analytic t l.2 d b n
  · intro p g
    obtain ⟨z,r,w⟩ := ((a _ _).2 n).mpr g
    exact (a _ _).1.mp ⟨_,r,w⟩
end
end Lens

#print axioms Lens.analytic_meet
#print axioms Lens.unrestricted_analytic
#print axioms Lens.bound_joint
