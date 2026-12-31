import PartialDisplay
/-! A Borel test on dense names gives the analytic bound for a partially consulted display. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X Y : Type} [TopologicalSpace P] [MetricSpace X] [MetricSpace Y] {A L : Set Y}
variable {n m i : ℕ} {y : ℕ → X} {z : ℕ → Y} {c : Y → X} {T : Y → Y} {v : P → Y}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}

theorem parts_borel [MeasurableSpace ((P × (ℕ → X)) × (ℕ → Y))]
    [BorelSpace ((P × (ℕ → X)) × (ℕ → Y))]
    (l : IsClosed L) (a : IsCompact A) (d : Continuous c) :
    MeasurableSet {p : (P × (ℕ → X)) × (ℕ → Y) |
      spread p.2 ⊆ consulted L A c (spread p.1.2)} := by
  simp only [restricted_list l a d,nearList]
  have e (i) : Continuous (fun p : (P × (ℕ → X)) × (ℕ → Y) => p.2 i) :=
    (continuous_apply _).comp continuous_snd
  exact bAnd (bAll fun i => (l.preimage (e i)).measurableSet)
    (bAll fun _ => bEx fun _ => bAll fun i => bImp
      ((isOpen_thickening.preimage (e i)).measurableSet)
      (bEx fun j => (isOpen_lt ((d.comp (e i)).dist
        ((continuous_apply j).comp continuous_fst.snd)) continuous_const).measurableSet))

theorem parts_analytic [CompactSpace Y] [PolishSpace Y] [PolishSpace X] [PolishSpace P]
    (t : Continuous T) (l : IsClosed L) (a : IsCompact A) (d : Continuous c) (b : Continuous v) :
    AnalyticSet {p : P × (ℕ → X) | Chorus.found T (v p.1) (consulted L A c (spread p.2))} := by
  letI : MeasurableSpace ((P × (ℕ → X)) × (ℕ → Y)) := borel _
  letI : BorelSpace ((P × (ℕ → X)) × (ℕ → Y)) := ⟨rfl⟩
  let D := {p : (P × (ℕ → X)) × (ℕ → Y) | spread p.2 ⊆ consulted L A c (spread p.1.2)}
  let G := fun _ : P × (ℕ → X) => T
  have p : continuousFamily G := t.comp continuous_snd
  have m : MeasurableSet D := parts_borel l a d
  have r := analytic_meet (all_recorded p (b.comp continuous_fst)) m.analyticSet
  have e : {p : P × (ℕ → X) | Chorus.found T (v p.1) (consulted L A c (spread p.2))} =
      Prod.fst '' (recordSets G (v ∘ Prod.fst) ∩ D) := by
    ext p
    constructor
    · rintro ⟨K,g,w⟩
      obtain ⟨x,rfl⟩ := enumerate w.1 w.2.1
      exact ⟨(p,x),⟨w,g⟩,rfl⟩
    · rintro ⟨⟨p,x⟩,⟨w,g⟩,rfl⟩
      exact ⟨_,g,w⟩
  rw [e]
  exact r.image_of_continuous continuous_fst

theorem tuples_partial [PolishSpace Y] [PolishSpace X] [PolishSpace P]
    (t : Continuous T) (l : IsOpen L) (a₀ : IsClosed A) (d : Continuous c) (b : Continuous v) (n : ℕ) :
    AnalyticSet {p : P × (ℕ → X) | finiteTest T (v p.1) (consulted L A c (spread p.2)) n} := by
  letI : MeasurableSpace ((P × (ℕ → X)) × (Fin (n+1) → Y)) := borel _
  letI : BorelSpace ((P × (ℕ → X)) × (Fin (n+1) → Y)) := ⟨rfl⟩
  let W := tupleOK T L (v ∘ Prod.fst : P × (ℕ → X) → Y) n ∩
    {p : (P × (ℕ → X)) × (Fin (n+1) → Y) | ∀ i, p.2 i ∈ A → c (p.2 i) ∈ spread p.1.2}
  have a : MeasurableSet W := (tupleBorel t l (b.comp continuous_fst) n).inter
    (bAll fun i => bImp (a₀.preimage ((continuous_apply i).comp continuous_snd)).measurableSet
      (belongs_borel (d.comp ((continuous_apply i).comp continuous_snd)) continuous_fst.snd))
  have r : {p : P × (ℕ → X) | finiteTest T (v p.1) (consulted L A c (spread p.2)) n} =
      Prod.fst '' W := by
    ext p
    constructor
    · rintro ⟨x,k,m⟩
      exact ⟨(p,x),⟨⟨fun i => (k (mem_range_self i)).1,(finite_basis _ _ _).mp m⟩,
        fun i u => (k (mem_range_self i)).2.resolve_left (fun e => e u)⟩,rfl⟩
    · rintro ⟨⟨p,x⟩,⟨⟨k,m⟩,h⟩,rfl⟩
      exact ⟨x,range_subset_iff.mpr fun i => ⟨k i,or_iff_not_imp_left.mpr (fun d => h i (by_contra d))⟩,(finite_basis _ _ _).mpr m⟩
  rw [r]
  exact a.analyticSet.image_of_continuous continuous_fst
end
end Lens

#print axioms Lens.parts_borel
#print axioms Lens.parts_analytic
#print axioms Lens.tuples_partial
