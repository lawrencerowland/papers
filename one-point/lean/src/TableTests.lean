import ColumnRows
/-! In the finite table strong centrality uses one entry per column, the right-ideal premise needs a row all of whose entries qualify. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {Q : Type} [Finite Q] {f g h : Q → Q} {b n m k : ℕ}
variable {p q r : Inside.Beta} {L R : Set Inside.Beta} {A : Inside.Days}
variable {a : ℕ+ → Q → Q} {V : Set (Q → Q)}

theorem lift_right_cell (u : separatedAt b a) (w : Inside.RightSide.minimalRight R)
    (v : p ∈ R) (e : p+p=p) (f₀ : f ∈ cells a) (z : columnAt a p ∘ f = f) :
    ∃ q ∈ R, q+q=q ∧ columnAt a q = f := by
  obtain ⟨r,t,h⟩ := column_lift u f₀.1
  obtain ⟨M,i,l⟩ := Inside.choose_minimal (Inside.full_image r).1
  obtain ⟨q,d,m,g⟩ := ideal_cross w l
  have y : columnAt a q ∘ columnAt a p = columnAt a p := by
    rw [←column_mul u _ (high_unit u.1 e),left_unit w d g v]
  have j := column_after u f₀ t h (i m)
  refine ⟨q,d,g,?_⟩
  calc
    _ = columnAt a q ∘ f := j.symm
    _ = columnAt a q ∘ (columnAt a p ∘ f) := congrArg (columnAt a q ∘ ·) z.symm
    _ = columnAt a p ∘ f := congrArg (· ∘ f) y
    _ = _ := z

theorem table_left_iff (u : separatedAt b a) {P : Inside.Beta → Prop}
    (d : ∀ p : Inside.Beta, p+p=p → (P p ↔ columnAt a p ∈ V)) :
    (∀ L, Inside.minimalLeft L → ∃ p ∈ L, p+p=p ∧ P p) ↔ leftTable a V := by
  constructor
  · intro h f v
    obtain ⟨r,t,g⟩ := column_lift u v.1
    obtain ⟨L,i,l⟩ := Inside.choose_minimal (Inside.full_image r).1
    obtain ⟨p,b,e,w⟩ := h _ l
    exact ⟨_,column_cell u e,column_after u v t g (i b),(d p e).mp w⟩
  intro h L l
  obtain ⟨p,s,e⟩ := Inside.take_idempotent l
  obtain ⟨f,v,g,r⟩ := h _ (column_cell u e)
  obtain ⟨q,b,j,w⟩ := lift_left_cell u l s e v g
  exact ⟨q,b,j,(d _ j).mpr (w.symm ▸ r)⟩

theorem table_right_iff (u : separatedAt b a) {P : Inside.Beta → Prop}
    (d : ∀ p : Inside.Beta, p+p=p → (P p ↔ columnAt a p ∈ V)) :
    (∃ R, Inside.RightSide.minimalRight R ∧ ∀ p ∈ R, p+p=p → P p) ↔
      rightTable a V := by
  constructor
  · rintro ⟨R,w,h⟩
    obtain ⟨M,_,a'⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
      ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
    obtain ⟨p,b,_,e⟩ := ideal_cross w a'
    refine ⟨_,column_cell u e,fun f l r => ?_⟩
    obtain ⟨q,m,g,w⟩ := lift_right_cell u w b e l r
    exact w ▸ (d q g).mp (h _ m g)
  rintro ⟨g,v,h⟩
  obtain ⟨R,w,b⟩ := has_rectangle (cuts_row u v)
  exact ⟨R,w,fun p t e => (d p e).mpr (h _ (column_cell u e) (b _ t e).2)⟩
end
end Lens

#print axioms Lens.lift_right_cell
#print axioms Lens.table_left_iff
#print axioms Lens.table_right_iff
