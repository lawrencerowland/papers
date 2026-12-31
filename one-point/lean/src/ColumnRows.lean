import ColumnProduct
/-! Idempotent columns provide a finite table. Left ideals can force an entire column and right ideals an entire row, in the indicated order. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {Q : Type} [Finite Q] {f g h : Q → Q} {b n m k : ℕ}
variable {p q r : Inside.Beta} {L R : Set Inside.Beta} {A : Inside.Days}
variable {a : ℕ+ → Q → Q} {V : Set (Q → Q)}

def leftTable (a : ℕ+ → Q → Q) (V : Set (Q → Q)) :=
  ∀ g ∈ cells a, ∃ f ∈ cells a, f ∘ g = f ∧ f ∈ V

def rightTable (a : ℕ+ → Q → Q) (V : Set (Q → Q)) :=
  ∃ g ∈ cells a, ∀ f ∈ cells a, g ∘ f = f → f ∈ V

theorem lift_left_cell (u : separatedAt b a) (l : Inside.minimalLeft L)
    (v : p ∈ L) (e : p+p=p) (f₀ : f ∈ cells a) (z : f ∘ columnAt a p = f) :
    ∃ q ∈ L, q+q=q ∧ columnAt a q = f := by
  let D := L ∩ {s | highDigits b s} ∩ {s | columnAt a s ∈ ({f} : Set _)}
  have c : IsClosed D := ((Inside.left_closed l).inter (high_closed b)).inter
    (column_closed a _)
  obtain ⟨q,h,t⟩ := column_lift u f₀.1
  have y : D.Nonempty := by
    refine ⟨q+p,⟨l.1.2 _ _ v, high_plus h (high_unit u.1 e)⟩,?_⟩
    change columnAt a (q+p) = f
    rw [column_mul u _ (high_unit u.1 e),t,z]
  have d : ∀ s ∈ D, ∀ t ∈ D, s+t ∈ D := by
    rintro s ⟨⟨_,i⟩,(j : columnAt a s = f)⟩ t ⟨⟨m,k⟩,(o : columnAt a t = f)⟩
    refine ⟨⟨l.1.2 _ _ m,high_plus i k⟩,?_⟩
    change columnAt a (s+t) = f
    rw [column_mul u _ k,j,o,f₀.2]
  obtain ⟨s,w,g⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left D y c.isCompact d
  exact ⟨s,w.1.1,g,w.2⟩

theorem cuts_row (u : separatedAt b a) (v : g ∈ cells a) :
    cutsLeft ({s | highDigits b s} ∩ {s | g ∘ columnAt a s = columnAt a s}) := by
  refine ⟨(high_closed b).inter (column_closed a {f | g ∘ f = f}),?_,?_⟩
  · rintro p ⟨t,(e : g ∘ columnAt a p = columnAt a p)⟩ q ⟨r,_⟩
    refine ⟨high_plus t r,?_⟩
    change g ∘ columnAt a (p+q) = columnAt a (p+q)
    rw [column_mul u _ r]
    exact congrArg (· ∘ columnAt a q) e
  intro M w
  obtain ⟨p,l,e⟩ := Inside.take_idempotent w
  obtain ⟨q,t,h⟩ := column_lift u v.1
  refine ⟨q+p,⟨high_plus t (high_unit u.1 e),?_⟩,w.1.2 _ _ l⟩
  change g ∘ columnAt a (q+p) = columnAt a (q+p)
  rw [column_mul u _ (high_unit u.1 e),h]
  exact congrArg (· ∘ columnAt a p) v.2
end
end Lens

#print axioms Lens.lift_left_cell
#print axioms Lens.cuts_row
