import ProfilePrices
/-! A countable basis and compactness give the unrestricted analytic bound for open targets. Closed targets are handled by names for compact sets. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [PolishSpace X]
variable {x : X} {K U V : Set X} {T : X → X} {u : P → X} {a : Profile P}

theorem closed_marks [CompactSpace X] (c : Continuous T) (o : IsClosed U)
    (v : Continuous u) : AnalyticSet {q | Chorus.found T (u q) U} := by
  letI : MetricSpace X := metrizableSpaceMetric _
  let G := fun _ : P => T
  have p : continuousFamily G := c.comp continuous_snd
  let F := ⋂ i : ℕ, (fun b : P × (ℕ → X) => b.2 i) ⁻¹' U
  have a : IsClosed F := isClosed_iInter fun _ => o.preimage
    ((continuous_apply _).comp continuous_snd)
  have e : {q | Chorus.found T (u q) U} = Prod.fst '' (recordSets G u ∩ F) := by
    ext q
    constructor
    · rintro ⟨K,g,w⟩
      obtain ⟨y,rfl⟩ := enumerate w.1 w.2.1
      exact ⟨(q,y),⟨w,mem_iInter.mpr fun i => g (subset_closure (mem_range_self i))⟩,rfl⟩
    · rintro ⟨⟨q,y⟩,⟨w,g⟩,rfl⟩
      exact ⟨_,closure_minimal (range_subset_iff.mpr fun i => mem_iInter.mp g i) o,w⟩
  rw [e]
  exact (analytic_meet (all_recorded p v) a.analyticSet).image_of_continuous continuous_fst

theorem open_marks [CompactSpace X] (c : Continuous T) (o : IsOpen U)
    (v : Continuous u) : AnalyticSet {q | Chorus.found T (u q) U} := by
  let B := {s : ↥(countableBasis X) // closure s.val ⊆ U}
  let F (i : B) := i.val.val
  let D (s : Finset B) := ⋃ i ∈ s, closure (F i)
  have l : U ⊆ ⋃ i, F i := by
    intro x b
    obtain ⟨K,g,w,h⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds b)
    obtain ⟨V,p,j,m⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp g
    exact mem_iUnion.mpr ⟨⟨⟨V,p⟩,(closure_minimal m w).trans h⟩,j⟩
  have d (s : Finset B) : IsClosed (D s) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have e : {q | Chorus.found T (u q) U} = ⋃ s : Finset B, {q | Chorus.found T (u q) (D s)} := by
    ext q
    constructor
    · rintro ⟨K,g,w⟩
      obtain ⟨s,t⟩ := w.1.isCompact.elim_finite_subcover F
        (fun i => isOpen_of_mem_countableBasis i.val.property) (g.trans l)
      refine mem_iUnion.mpr ⟨s,K,fun y b => ?_,w⟩
      obtain ⟨i,a,f⟩ := mem_iUnion₂.mp (t b)
      exact mem_iUnion₂.mpr ⟨i,a,subset_closure f⟩
    · intro h
      obtain ⟨s,K,g,w⟩ := mem_iUnion.mp h
      refine ⟨K,fun y b => ?_,w⟩
      obtain ⟨i,_,f⟩ := mem_iUnion₂.mp (g b)
      exact i.property f
  rw [e]
  exact AnalyticSet.iUnion fun s => closed_marks c (d s) v

theorem closed_finite (c : Continuous T) (o : IsClosed U) (v : Continuous u) (n : ℕ) :
    AnalyticSet {q | finiteTest T (u q) U n} := by
  letI : MeasurableSpace (P × (Fin (n+1) → X)) := borel _
  letI : BorelSpace (P × (Fin (n+1) → X)) := ⟨rfl⟩
  let F := ⋂ i : Fin (n+1), (fun b : P × (Fin (n+1) → X) => b.2 i) ⁻¹' U
  have a : IsClosed F := isClosed_iInter fun _ => o.preimage
    ((continuous_apply _).comp continuous_snd)
  have e : {q | finiteTest T (u q) U n} = Prod.fst '' (tupleOK T univ u n ∩ F) := by
    ext q
    constructor
    · rintro ⟨y,h,g⟩
      exact ⟨(q,y),⟨⟨fun _ => mem_univ _,(finite_basis _ _ _).mp g⟩,
        mem_iInter.mpr fun i => h (mem_range_self i)⟩,rfl⟩
    · rintro ⟨⟨q,y⟩,⟨⟨_,l⟩,g⟩,rfl⟩
      exact ⟨y,range_subset_iff.mpr fun i => mem_iInter.mp g i,(finite_basis _ _ _).mpr l⟩
  rw [e]
  exact (analytic_meet (tupleBorel c isOpen_univ v n).analyticSet a.analyticSet).image_of_continuous
    continuous_fst

end
end Lens

#print axioms Lens.closed_marks
#print axioms Lens.open_marks
#print axioms Lens.closed_finite
