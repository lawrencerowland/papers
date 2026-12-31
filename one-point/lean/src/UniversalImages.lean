import PlanImages
/-! Program the successful palettes and the exact images of the inclusion-minimal plans at the same time, with distinct physical starts even for empty rows. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {c d e : Hue × Hue} {O : Set Tape}

def chartTable (S : Set (P × Album)) (u : P → Tape) :=
  (∀ q D, available nextBit torch screen (u q) D ↔
    D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D) ∧
  (∀ q D, displayedPlan (u q) D ↔
    D = univ ∨ ∃ (H : Album) (z : Hue), (q,H) ∈ S ∧ D = insert z (spanOf H)) ∧
  sections nextBit torch screen u S

theorem universal_images [PolishSpace P] (v : Continuous j₀) (w : Injective j₀)
    (a : AnalyticSet S) : ∃ u : P → Tape, Continuous u ∧ Injective u ∧
      (∀ q, u q ∈ board) ∧ chartTable S u := by
  let R := S ∪ offerList univ sample
  have l : AnalyticSet R := analytic_union a (list_analytic isClosed_univ.analyticSet _)
  obtain ⟨C,d,b,p⟩ := exclusive v w l
  refine ⟨_,begin_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),?_,
    fun _ => mem_range_self _,?_,?_,fun _ _ e => tape_section b (Or.inl e)⟩
  · intro q x h
    obtain ⟨o,e,_⟩ := b.2 q sample (Or.inr ⟨mem_univ _,rfl⟩)
    have u := congrFun (bank_injective h) vault
    simp only [comp_apply,deposited] at u
    exact w (p _ _ _ e (same_branch d e u))
  · intro q D
    simp only [Function.comp_apply,permitted_tape d b]
    constructor
    · rintro (h|⟨H,(e|⟨_,rfl⟩),u⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_,e,u⟩
      · rw [dense_list] at u
        exact Or.inl (eq_univ_of_univ_subset u)
    · rintro (h|⟨H,e,u⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_,Or.inl e,u⟩
  · intro q D
    simp only [Function.comp_apply,plan_images d b]
    constructor
    · rintro (h|⟨H,z,(e|⟨_,rfl⟩),u⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_,_,e,u⟩
      · left
        simpa [dense_list] using u
    · rintro (h|⟨H,z,e,u⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_,_,Or.inl e,u⟩
end
end Lens

#print axioms Lens.universal_images
