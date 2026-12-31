import MatchingBranch
/-! In a two-parameter family, compact entry may be prescribed between the unavoidable cases and the passing diaries. Separate the questions that force a yes at every value of the second parameter. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}
variable {w : P → Tape}
variable {C : Set (P × Hue × Hue)} {l b : Hue} {V : Hue → Hue → Set X}
variable {K L : Set Tape}


def unavoidable (a : Profile P) (B : ℕ → Set (P × Hue)) : Set (P × Hue) :=
  (Prod.fst ⁻¹' a.inside) ∪ ⋃ n, B n

structure secondLaw (a : Profile P) (R : Set (P × Hue)) (B : ℕ → Set (P × Hue))
    (C : Set (P × Hue × Hue)) : Prop where
  first : dialCostLaw a R B
  analytic : AnalyticSet C
  forced : ∀ q z w, (q,z) ∈ unavoidable a B → (q,z,w) ∈ C
  below : ∀ q z w, (q,z,w) ∈ C → (q,z) ∈ R

def showsSecond (T : X → X) (V : Hue → Hue → Set X) (f : P → X) (a : Profile P)
    (R : Set (P × Hue)) (B : ℕ → Set (P × Hue)) (C : Set (P × Hue × Hue)) :=
  (∀ w, showsDialCosts T (fun z => V z w) f a R B) ∧
  ∀ q z w, compactEntry T (f q) (V z w) ↔ (q,z,w) ∈ C

theorem forced_subset (h : dialCostLaw a R B) : unavoidable a B ⊆ R := by
  rintro ⟨q,z⟩ (d|d)
  · exact (h.base.2 z).insideDates d
  obtain ⟨n,d⟩ := mem_iUnion.mp d
  exact h.succeeds n d

theorem forced_law [PolishSpace P] (h : dialCostLaw a R B) :
    dialCostLaw a (unavoidable a B) B := by
  have m := h.base.2 0
  have u : AnalyticSet (unavoidable a B) := analytic_union
    (m.insideAnalytic.preimage continuous_fst) (AnalyticSet.iUnion h.analytic)
  refine ⟨⟨u,?_⟩,h.analytic,h.increase,h.includes,h.below,
    fun n => subset_union_of_subset_right (subset_iUnion _ n) _,h.first⟩
  intro z
  refine ⟨m.insideAnalytic,u.preimage (continuous_id.prod_mk (continuous_const (y:=z))),
    m.closedAnalytic,m.costAnalytic,m.edgeAnalytic,m.costUp,m.edgeUp,
    fun _ d => Or.inl d,fun _ d => (h.base.2 z).datesClosed (forced_subset h d),
    m.costInside,m.costEdge,m.edgeClosed,fun q d => ?_⟩
  exact Or.inr (mem_iUnion.mpr ⟨0,h.first q z d⟩)

def branchMenu (a : Profile P) (R : Set (P × Hue)) (B : ℕ → Set (P × Hue))
    (C : Set (P × Hue × Hue)) :=
  pricedDials a (unavoidable a B) B ∪
    ((fun p : P × Hue => (p.1,branchList p.2 absentKey)) '' R ∪
      (fun p : P × Hue × Hue => (p.1,branchList p.2.1 (keyed p.2.2))) '' C)

theorem branch_analytic [PolishSpace P] (h : secondLaw a R B C) :
    AnalyticSet (branchMenu a R B C) :=
  analytic_union (priced_dial_analytic (forced_law h.first))
    (analytic_union (h.first.base.1.image_of_continuous
      (continuous_fst.prod_mk (branch_cont.comp (continuous_snd.prod_mk continuous_const))))
      (h.analytic.image_of_continuous (continuous_fst.prod_mk
        (branch_cont.comp (continuous_snd.fst.prod_mk (keyed_cont.comp continuous_snd.snd))))))

theorem branch_lookup : (q,H) ∈ branchMenu a R B C ↔ (q,H) ∈ pricedDials a (unavoidable a B) B ∨
    (∃ z, (q,z) ∈ R ∧ H = branchList z absentKey) ∨
    (∃ z w, (q,z,w) ∈ C ∧ H = branchList z (keyed w)) := by
  constructor
  · rintro (d|⟨⟨q',z⟩,v,e⟩|⟨⟨q',z,w⟩,v,e⟩)
    · exact Or.inl d
    · have s : q' = q := congrArg Prod.fst e
      subst q'
      exact Or.inr (Or.inl ⟨z,v,(congrArg Prod.snd e).symm⟩)
    · have s : q' = q := congrArg Prod.fst e
      subst q'
      exact Or.inr (Or.inr ⟨z,w,v,(congrArg Prod.snd e).symm⟩)
  rintro (d|⟨z,v,rfl⟩|⟨z,w,v,rfl⟩)
  · exact Or.inl d
  · exact Or.inr (Or.inl ⟨(q,z),v,rfl⟩)
  · exact Or.inr (Or.inr ⟨(q,z,w),v,rfl⟩)

theorem branch_short (h : (q,H) ∈ branchMenu a R B C) (b : affordable n H) :
    (q,H) ∈ pricedDials a (unavoidable a B) B := by
  rcases branch_lookup.mp h with d|⟨z,_,rfl⟩|⟨z,w,_,rfl⟩
  · exact d
  · exact (branch_price _ _ _ b).elim
  · exact (branch_price _ _ _ b).elim
end
end Lens

#print axioms Lens.forced_subset
#print axioms Lens.forced_law
#print axioms Lens.branch_analytic
#print axioms Lens.branch_lookup
#print axioms Lens.branch_short
