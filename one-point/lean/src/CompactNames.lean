import CompactApproach
import EntryAnalytic
/-! For jointly open questions, a test on the whole closed set named by a sequence is Borel. Requiring membership of only the names themselves would not suffice. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Chorus
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [PolishSpace X]
variable {T : X → X} {v : P → X} {O : P → Set X} {U : Set X} {x : X} {n m : ℕ}
variable [CompactSpace X] {K : Set X} {G : Set (P × X)}


def keptBy (G : Set (P × X)) (b : P × (ℕ → X)) :=
  ∀ y ∈ closure (range b.2), (b.1,y) ∈ G

theorem kept_borel (o : IsOpen G)
    [MeasurableSpace (P × (ℕ → X))] [BorelSpace (P × (ℕ → X))] :
    MeasurableSet {b | keptBy G b} := by
  letI : MetricSpace (P × X) := metrizableSpaceMetric _
  let B := {s : ↥(countableBasis (P × X)) // closure s.val ⊆ G}
  let F (i : B) := i.val.val
  let D (s : Finset B) := ⋃ i ∈ s, closure (F i)
  have l : G ⊆ ⋃ i, F i := by
    intro x b
    obtain ⟨K,g,w,h⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds b)
    obtain ⟨V,p,j,m⟩ := (isBasis_countableBasis (P × X)).mem_nhds_iff.mp g
    exact mem_iUnion.mpr ⟨⟨⟨V,p⟩,(closure_minimal m w).trans h⟩,j⟩
  have d (s : Finset B) : IsClosed (D s) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have e : {b | keptBy G b} = {b : P × (ℕ → X) | ∃ s, ∀ j, (b.1,b.2 j) ∈ D s} := by
    ext ⟨p,y⟩
    constructor
    · intro h
      let f := fun x : X => (p,x)
      have c : Continuous f := continuous_const.prod_mk continuous_id
      have a : f '' closure (range y) ⊆ G := image_subset_iff.mpr fun _ e => h _ e
      obtain ⟨s,m⟩ := (isClosed_closure.isCompact.image c).elim_finite_subcover F
        (fun i => isOpen_of_mem_countableBasis i.val.property) (a.trans l)
      refine ⟨s,fun j => ?_⟩
      obtain ⟨i,b,u⟩ := mem_iUnion₂.mp (m (mem_image_of_mem f (subset_closure (mem_range_self j))))
      exact mem_iUnion₂.mpr ⟨i,b,subset_closure u⟩
    · rintro ⟨s,h⟩ x e
      have a : closure (range y) ⊆ (fun x : X => (p,x)) ⁻¹' D s :=
        closure_minimal (range_subset_iff.mpr h)
          ((d s).preimage (continuous_const.prod_mk continuous_id))
      obtain ⟨i,_,b⟩ := mem_iUnion₂.mp (a e)
      exact i.property b
  rw [e]
  exact bEx fun s => bAll fun i =>
    ((d s).preimage (continuous_fst.prod_mk ((continuous_apply i).comp continuous_snd))).measurableSet

def basicUnion (s : Finset (countableBasis X)) := ⋃ i ∈ s, i.val

theorem basic_open (s : Finset (countableBasis X)) : IsOpen (basicUnion s) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_of_mem_countableBasis i.property

theorem inside_union {V : Set X} (c : IsCompact K) (o : IsOpen V) (h : K ⊆ V) :
    ∃ s : Finset (countableBasis X), K ⊆ basicUnion s ∧ basicUnion s ⊆ V := by
  let B := {i : ↥(countableBasis X) // i.val ⊆ V}
  let F (i : B) := i.val.val
  have a : K ⊆ ⋃ i, F i := by
    intro x b
    obtain ⟨W,w,u,l⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp (o.mem_nhds (h b))
    exact mem_iUnion.mpr ⟨⟨⟨W,w⟩,l⟩,u⟩
  obtain ⟨s,m⟩ := c.elim_finite_subcover F
    (fun i => isOpen_of_mem_countableBasis i.val.property) a
  refine ⟨s.image Subtype.val,fun _ b => ?_,fun _ e => ?_⟩
  · obtain ⟨i,l,d⟩ := mem_iUnion₂.mp (m b)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ l,d⟩
  obtain ⟨i,l,d⟩ := mem_iUnion₂.mp e
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp l
  exact j.property d
end
end Lens

#print axioms Lens.kept_borel
#print axioms Lens.basic_open
#print axioms Lens.inside_union
