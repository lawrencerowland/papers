import LayerEntries
/-! Every budget is tested by exactly three ordinary finite comparisons. The finite team may be chosen minimal in the original sense. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {r : ℕ → ℕ} {i j t n k m : ℕ} {A B : Bank}
variable {D E M N : Shade} {K J U V : Set Tape} {x y : Tape} {I : Dates}

theorem name_subplan {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : X → X} {y : Fin (n+1) → X} {J : Set X} {x : X}
    (a : J ⊆ range y) (h : irredundant T x J) :
    ∃ z : Fin (n+1) → X, range z = J := by
  have w : id '' J ⊆ range y := by rwa [image_id]
  obtain ⟨z,b,v⟩ := within_budget w (injOn_of_injective injective_id _) h.1 (Subset.refl J)
  exact ⟨z,h.2 _ b v⟩

theorem budget_enter (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (s : M ⊆ D ∪ E) (b : x ∈ board) (h : finiteTest nextBit x (screened N) n)
    (l : N = D ∨ N = E ∨ N = M) : entryCost nextBit x (dialLamp r D E M) n := by
  obtain ⟨y,p,u⟩ := h
  obtain ⟨J,w,k⟩ := pare u
  obtain ⟨v,rfl⟩ := name_subplan w k
  have d := w.trans p
  have z : range v ⊆ screened D ∨ range v ⊆ screened E ∨ range v ⊆ screened M := by
    rcases l with rfl|rfl|rfl
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
    · exact Or.inr (Or.inr d)
  refine ⟨v,?_,k.1,?_⟩
  · apply ((window_marks g a e M (board_aligned b)).2.2.2 _ k).mpr
    intro y f
    rcases z with j|j|j
    · exact ⟨(j f).1,Or.inl (j f).2⟩
    · exact ⟨(j f).1,Or.inr (j f).2⟩
    · exact ⟨(j f).1,s (j f).2⟩
  · obtain ⟨A,rfl⟩ := b
    exact enters_dial g a e s k z

theorem three_prices (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (f : IsClosed M) (s : M ⊆ D ∪ E) (b : x ∈ board) (n : ℕ) :
    entryCost nextBit x (dialLamp r D E M) n ↔
      finiteTest nextBit x (screened D) n ∨ finiteTest nextBit x (screened E) n ∨
        finiteTest nextBit x (screened M) n := by
  constructor
  · rintro ⟨y,_,h,v⟩
    obtain ⟨J,l,w,u,q⟩ := thin_entry continuous_next tape_minimal (window_open r a e M)
      (finite_range y) h v
    have j := (dial_entry_iff g a e d f s b ((finite_range y).subset l) w
      (u.trans (dial_closure_in _ _ _ _))).mp q
    obtain ⟨z,rfl⟩ := name_subplan l w
    rcases j with k|k|k
    · exact Or.inl ⟨z,k,w.1⟩
    · exact Or.inr (Or.inl ⟨z,k,w.1⟩)
    · exact Or.inr (Or.inr ⟨z,k,w.1⟩)
  · rintro (h|h|h)
    · exact budget_enter g a e s b h (Or.inl rfl)
    · exact budget_enter g a e s b h (Or.inr (Or.inl rfl))
    · exact budget_enter g a e s b h (Or.inr (Or.inr rfl))
end
end Lens

#print axioms Lens.name_subplan
#print axioms Lens.budget_enter
#print axioms Lens.three_prices
