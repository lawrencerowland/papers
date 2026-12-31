import EntryBasis
/-! For a jointly open family, success at every finite approach cost is analytic jointly in the start and the parameter. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Chorus
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [PolishSpace X]
variable {T : X → X} {v : P → X} {O : P → Set X} {U : Set X} {x : X} {n m : ℕ}

theorem basis_borel (t : Continuous T) (o : IsOpen {b : P × X | b.2 ∈ O b.1}) (n : ℕ)
    [MeasurableSpace (P × (Fin (n+1) → X))] [BorelSpace (P × (Fin (n+1) → X))] :
    MeasurableSet {b : P × (Fin (n+1) → X) | enterBasis T b.2 (O b.1)} := by
  have c (i : Fin (n+1)) : Continuous (fun p : P × (Fin (n+1) → X) => p.2 i) :=
    (continuous_apply _).comp continuous_snd
  unfold enterBasis
  refine bAll fun d => bImp (bAll fun i => ?_) (bEx fun k => bAll fun i => ?_)
  · exact ((isOpen_of_mem_countableBasis (d i).property).preimage (c i)).measurableSet
  have l : IsOpen (⋃ j, (d j).val) :=
    isOpen_iUnion fun j => isOpen_of_mem_countableBasis (d j).property
  have p := (t.iterate k).comp (c i)
  exact bAnd (l.preimage p).measurableSet
    (o.preimage (continuous_fst.prod_mk p)).measurableSet

theorem entry_analytic [CompactSpace X] (t : Continuous T) (h : Minimal T)
    (o : IsOpen {b : P × X | b.2 ∈ O b.1}) (u : Continuous v) (n : ℕ) :
    AnalyticSet {p | entryCost T (v p) (O p) n} := by
  letI : MeasurableSpace (P × (Fin (n+1) → X)) := borel _
  letI : BorelSpace (P × (Fin (n+1) → X)) := ⟨rfl⟩
  let F := {b : P × (Fin (n+1) → X) | enterBasis T b.2 (O b.1)}
  have b (p : P) : IsOpen (O p) := o.preimage
    (show Continuous (fun x : X => (p,x)) from continuous_const.prod_mk continuous_id)
  have e : {p | entryCost T (v p) (O p) n} = Prod.fst '' (tupleOK T univ v n ∩ F) := by
    ext p
    rw [mem_setOf_eq,entry_tuple t h (b p)]
    constructor
    · rintro ⟨y,a,q⟩
      exact ⟨(p,y),⟨⟨fun _ => mem_univ _,(finite_basis _ _ _).mp a⟩,
        (entry_basis _ _ _).mp q⟩,rfl⟩
    rintro ⟨⟨p,y⟩,⟨a,q⟩,rfl⟩
    exact ⟨y,(finite_basis _ _ _).mpr a.2,(entry_basis _ _ _).mpr q⟩
  rw [e]
  exact ((tupleBorel t isOpen_univ u n).inter (basis_borel t o n)).analyticSet.image_of_continuous
    continuous_fst
end
end Lens

#print axioms Lens.basis_borel
#print axioms Lens.entry_analytic
