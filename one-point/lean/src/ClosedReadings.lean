import JointPrice
/-! Membership in a closed list of permitted values is Borel. Projection of the permitted finite tuples gives the analytic bound. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [MetricSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem belongs {x : X} : x ∈ spread y ↔ ∀ n, nearList n y x := by
  rw [spread,Metric.mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨_,⟨i,rfl⟩,t⟩ := h (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨i,t⟩
  · intro h ε e
    obtain ⟨n,a⟩ := exists_nat_one_div_lt e
    obtain ⟨i,b⟩ := h n
    exact ⟨_,mem_range_self i,b.trans a⟩

theorem belongs_borel {f : Z → X} {g : Z → (ℕ → X)} (a : Continuous f) (b : Continuous g) :
    MeasurableSet {z | f z ∈ spread (g z)} := by
  simp only [belongs,nearList]
  exact bAll fun _ => bEx fun _ => (isOpen_lt
    (a.dist ((continuous_apply _).comp b)) continuous_const).measurableSet

theorem tuples_analytic [PolishSpace Y] [PolishSpace X] [PolishSpace P]
    (t : Continuous T) (l : IsOpen L) (d : Continuous c) (b : Continuous v) (n : ℕ) :
    AnalyticSet {p : P × (ℕ → X) | finiteTest T (v p.1) (colourTest L c (spread p.2)) n} := by
  letI : MeasurableSpace ((P × (ℕ → X)) × (Fin (n+1) → Y)) := borel _
  letI : BorelSpace ((P × (ℕ → X)) × (Fin (n+1) → Y)) := ⟨rfl⟩
  let W := tupleOK T L (v ∘ Prod.fst : P × (ℕ → X) → Y) n ∩
    {p : (P × (ℕ → X)) × (Fin (n+1) → Y) | ∀ i, c (p.2 i) ∈ spread p.1.2}
  have a : MeasurableSet W := (tupleBorel t l (b.comp continuous_fst) n).inter
    (bAll fun i => belongs_borel (d.comp ((continuous_apply i).comp continuous_snd)) continuous_fst.snd)
  have r : {p : P × (ℕ → X) | finiteTest T (v p.1) (colourTest L c (spread p.2)) n} =
      Prod.fst '' W := by
    ext p
    constructor
    · rintro ⟨x,k,m⟩
      exact ⟨(p,x),⟨⟨fun i => (k (mem_range_self i)).1,(finite_basis _ _ _).mp m⟩,
        fun i => (k (mem_range_self i)).2⟩,rfl⟩
    · rintro ⟨⟨p,x⟩,⟨⟨k,m⟩,h⟩,rfl⟩
      exact ⟨x,range_subset_iff.mpr fun i => ⟨k i,h i⟩,(finite_basis _ _ _).mpr m⟩
  rw [r]
  exact a.analyticSet.image_of_continuous continuous_fst
end
end Lens

#print axioms Lens.belongs
#print axioms Lens.belongs_borel
#print axioms Lens.tuples_analytic
