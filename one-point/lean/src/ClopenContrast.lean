import ProfileLaw
/-! A clopen target identifies the tests inside, by dates, and in the closure. These equalities are precisely the additional constraints in the clopen case. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {X : Type} [TopologicalSpace X] {T : X → X} {V : Set X} {v : P → X}
variable {a : Profile P}

def collapsed (a : Profile P) :=
  a.inside = a.dates ∧ a.inside = a.closed ∧ a.cost = a.edgeCost

theorem clopen_constraints [CompactSpace X] (c : Continuous T)
    (o : IsClopen V) (b : showsProfile T V v a) : collapsed a := by
  refine ⟨Set.ext fun q => ?_,Set.ext fun q => ?_,funext fun n => Set.ext fun q => ?_⟩
  · exact (b.inside q).symm.trans ((Chorus.target c o).symm.trans (b.dates q))
  · rw [←b.inside,←b.closed,o.1.closure_eq]
  · rw [←b.cost,←b.edgeCost,o.1.closure_eq]

theorem clopen_profile [PolishSpace P] (v : Continuous j) (w : Injective j) (a : Profile P) :
    coherent a ∧ collapsed a ↔
      ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
        showsProfile nextBit (screened (rule₀ ∩ rule₁)) u a := by
  have b := screen_closed_open (first_rules.1.inter first_rules.2)
  constructor
  · rintro ⟨h,e,s,t⟩
    obtain ⟨u,l,i,m⟩ := programme_menu v w (catalogue_analytic h) (catalogue_total _)
    refine ⟨u,l,i,fun q => (m.1 q).1.1,inside_test h m,fun q => ?_,fun q => ?_,
      price_inside h m,fun q n => ?_⟩
    · rw [Chorus.target continuous_next b,inside_test h m,e]
    · rw [b.1.closure_eq,inside_test h m,s]
    · rw [b.1.closure_eq,price_inside h m,t]
  · rintro ⟨g,l,_,_,t⟩
    haveI : PolishSpace Tape := tape_polish
    exact ⟨obligatory continuous_next tape_minimal b.2 l t,clopen_constraints continuous_next b t⟩

def priceTwo : Profile Baire where
  inside := ∅
  dates := ∅
  closed := univ
  cost := fun _ => ∅
  edgeCost := fun n => if n = 0 then ∅ else univ

theorem coherent_two : coherent priceTwo := by
  have e : AnalyticSet (∅ : Set Baire) := isClosed_empty.analyticSet
  have b : AnalyticSet (univ : Set Baire) := isClosed_univ.analyticSet
  refine ⟨e,e,b,fun _ => e,?_,fun _ _ _ => Subset.rfl,?_,Subset.rfl,empty_subset _,
    fun _ => empty_subset _,fun _ => empty_subset _,fun _ => subset_univ _,Subset.rfl⟩
  · rintro (_|_)
    · exact e
    · exact b
  · intro i j h
    by_cases p : i = 0
    · simp [priceTwo,p]
    · simp [priceTwo,p,show j ≠ 0 by omega]

theorem two_boundary {V : Set Tape} (h : allProfiles V) :
    ∃ x ∈ board, finiteTest nextBit x (closure V) 1 ∧
      ¬finiteTest nextBit x (closure V) 0 ∧ Diary nextBit x V ∉ central ∧ ¬Chorus.found nextBit x V := by
  obtain ⟨u,_,_,s,d⟩ := (h (continuous_id (X:=Baire)) injective_id priceTwo).mp coherent_two
  let q : Baire := fun _ => 0
  exact ⟨_,s q,(d.edgeCost q 1).mpr (mem_univ _),fun g => (d.edgeCost q 0).mp g,
    fun g => (d.dates q).mp g,fun g => (d.inside q).mp g⟩

theorem proper_open {V : Set Tape} (h : allProfiles V) : ¬IsClosed V := by
  intro c
  obtain ⟨x,_,⟨y,g,w⟩,_,_,f⟩ := two_boundary h
  rw [c.closure_eq] at g
  exact f ⟨_,g,w⟩

end
end Lens

#print axioms Lens.clopen_constraints
#print axioms Lens.clopen_profile
#print axioms Lens.coherent_two
#print axioms Lens.two_boundary
#print axioms Lens.proper_open
