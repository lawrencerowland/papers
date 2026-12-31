import ProfileColours
/-! One analytic relation carries all five columns. The always available spare list keeps the inputs distinct and is excluded by either colour rule. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}

theorem analytic_union {Y : Type} [TopologicalSpace Y] {A B : Set Y}
    (h : AnalyticSet A) (g : AnalyticSet B) : AnalyticSet (A ∪ B) := by
  let F : Bool → Set Y := fun b => if b then A else B
  have e : A ∪ B = ⋃ b, F b := by
    ext y
    simp [F,or_comm]
  rw [e]
  refine AnalyticSet.iUnion ?_
  rintro (_|_)
  · exact g
  · exact h

def offerList (T : Set P) (H : Album) := {p : P × Album | p.1 ∈ T ∧ p.2 = H}
def offerPrices (F : ℕ → Set P) (H : Album) :=
  {p : P × Album | ∃ n, p.1 ∈ F n ∧ p.2 = shortList H n}

theorem list_analytic {T : Set P} (h : AnalyticSet T) (H : Album) :
    AnalyticSet (offerList T H) := by
  have e : offerList T H = (fun p : P => (p,H)) '' T := by
    ext ⟨p,K⟩
    exact ⟨fun g => ⟨_,g.1,Prod.ext rfl g.2.symm⟩,by rintro ⟨t,b,e⟩;cases e;exact ⟨b,rfl⟩⟩
  rw [e]
  exact h.image_of_continuous (continuous_id.prod_mk continuous_const)

theorem prices_analytic {F : ℕ → Set P} (h : ∀ n, AnalyticSet (F n)) (H : Album) :
    AnalyticSet (offerPrices F H) := by
  have e : offerPrices F H = ⋃ n, offerList (F n) (shortList H n) := by
    ext p
    simp only [mem_iUnion,offerPrices,offerList,mem_setOf]
  rw [e]
  exact AnalyticSet.iUnion fun n => list_analytic (h n) _

def catalogue (a : Profile P) :=
  offerList univ spareList ∪ (offerList a.inside innerList ∪
  (offerList a.dates sideList ∪ (offerList a.closed mixedList ∪
  (offerPrices a.cost innerList ∪ offerPrices a.edgeCost mixedList))))

theorem catalogue_analytic [PolishSpace P] (h : coherent a) : AnalyticSet (catalogue a) :=
  analytic_union (list_analytic isClosed_univ.analyticSet _)
    (analytic_union (list_analytic h.insideAnalytic _)
      (analytic_union (list_analytic h.datesAnalytic _)
        (analytic_union (list_analytic h.closedAnalytic _)
          (analytic_union (prices_analytic h.costAnalytic _) (prices_analytic h.edgeAnalytic _)))))

theorem catalogue_total (a : Profile P) (q : P) : ∃ H, (q,H) ∈ catalogue a :=
  ⟨spareList,Or.inl ⟨mem_univ _,rfl⟩⟩

theorem lookup_list :
    (q,H) ∈ catalogue a ↔
      H = spareList ∨ q ∈ a.inside ∧ H = innerList ∨ q ∈ a.dates ∧ H = sideList ∨
      q ∈ a.closed ∧ H = mixedList ∨ (∃ n, q ∈ a.cost n ∧ H = shortList innerList n) ∨
      ∃ n, q ∈ a.edgeCost n ∧ H = shortList mixedList n := by
  simp only [catalogue,offerList,offerPrices,mem_union,mem_setOf,mem_univ,true_and]

end
end Lens

#print axioms Lens.analytic_union
#print axioms Lens.list_analytic
#print axioms Lens.prices_analytic
#print axioms Lens.catalogue_analytic
#print axioms Lens.catalogue_total
#print axioms Lens.lookup_list
