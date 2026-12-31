import AnalyticMarks
/-! Diary membership has analytic complexity even when the positive event at each date is only analytic. The proof projects a subordinate word in the central family. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [PolishSpace P] [PolishSpace X]
variable {x : X} {K U V : Set X} {T : X → X} {u : P → X} {a : Profile P}

theorem analytic_dates {R : P → Dates}
    (b : ∀ t, 0 < t → AnalyticSet {q | t ∈ R q}) :
    AnalyticSet {q | R q ∈ central} := by
  let F := fun t : ℕ => {p : P × Word | 0 < t → p.2 t = true → t ∈ R p.1}
  have a (t : ℕ) : AnalyticSet (F t) := by
    by_cases z : 0 < t
    · have g : F t = {p : P × Word | p.2 t = false} ∪ Prod.fst ⁻¹' {q | t ∈ R q} := by
        ext p
        cases h : p.2 t <;> simp [F,z,h]
      rw [g]
      exact analytic_union
        (isClosed_eq ((continuous_apply t).comp continuous_snd) continuous_const).analyticSet
        ((b _ z).preimage continuous_fst)
    · rw [show F t = univ by ext y;simp [F,z]]
      exact isClosed_univ.analyticSet
  have e : {q | R q ∈ central} = Prod.fst '' ((Prod.snd ⁻¹' DC) ∩ ⋂ t, F t) := by
    ext q
    constructor
    · intro l
      let w : Word := fun i => decide (i ∈ R q)
      have f : days w ∈ central := by
        obtain ⟨Y,a,r,m,S,c,d,y,V,o,g,h⟩ := (show R q ∈ central from l)
        exact ⟨Y,a,r,m,S,c,d,y,V,o,g,fun i p b => ⟨p,decide_eq_true (h _ p b)⟩⟩
      exact ⟨(q,w),⟨f,mem_iInter.mpr fun _ _ u => of_decide_eq_true u⟩,rfl⟩
    · rintro ⟨⟨q,w⟩,⟨z,h⟩,rfl⟩
      obtain ⟨Y,a,r,m,S,c,d,y,V,o,g,j⟩ := (show days w ∈ central from z)
      exact ⟨Y,a,r,m,S,c,d,y,V,o,g,fun i p b => mem_iInter.mp h i p (j i p b).2⟩
  rw [e]
  exact (analytic_meet (upper.preimage continuous_snd) (AnalyticSet.iInter a)).image_of_continuous
    continuous_fst

theorem open_diary (c : Continuous T) (o : IsOpen U) (v : Continuous u) :
    AnalyticSet {q | Diary T (u q) U ∈ central} := by
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  refine analytic_dates (R:=fun q => Diary T (u q) U) (fun t p => ?_)
  have h : {q | t ∈ Diary T (u q) U} = (T^[t] ∘ u) ⁻¹' U := by
    ext q;simp [Diary,p]
  rw [h]
  exact (o.preimage ((c.iterate t).comp v)).measurableSet.analyticSet

end
end Lens

#print axioms Lens.analytic_dates
#print axioms Lens.open_diary
