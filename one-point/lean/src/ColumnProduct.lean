import ColumnValues
/-! Multiplication holds whenever the second ultrafilter is divisible by every power of the base. Every column is obtained that way. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {Q : Type} [Finite Q] {f g h : Q → Q} {b n m k : ℕ}
variable {p q r : Inside.Beta} {L R : Set Inside.Beta} {A : Inside.Days}
variable {a : ℕ+ → Q → Q} {V : Set (Q → Q)}

theorem column_mul (u : separatedAt b a) (p : Inside.Beta) (w : highDigits b q) :
    columnAt a (p+q) = columnAt a p ∘ columnAt a q := by
  apply column_is.mpr
  change ∀ᶠ n : ℕ+ in p+q, a n = _
  rw [Ultrafilter.eventually_add]
  refine (column_value a p).mono fun n v => ?_
  obtain ⟨k,h⟩ := u.2.1 n
  refine ((column_value a q).and (show ∀ᶠ t : ℕ+ in q, b^k ∣ t.val from w k)).mono ?_
  rintro t ⟨j,e⟩
  rw [h t e,v,j]

theorem column_lift (u : separatedAt b a) (v : f ∈ range a) :
    ∃ p, highDigits b p ∧ columnAt a p = f := by
  obtain ⟨n,rfl⟩ := v
  let D (k : ℕ) := {p : Inside.Beta | {t : ℕ+ | b^k ∣ t.val ∧ a t = a n} ∈ p}
  have l : Directed (· ⊇ ·) D := by
    have a' {i j : ℕ} (h : i ≤ j) : D j ⊆ D i := by
      intro p v
      exact Filter.mem_of_superset v (fun t g => ⟨dvd_trans (pow_dvd_pow _ h) g.1,g.2⟩)
    exact fun i j => ⟨max i j,a' (le_max_left _ _),a' (le_max_right _ _)⟩
  have j (k) : (D k).Nonempty := by
    obtain ⟨t,r⟩ := u.2.2 n k
    exact ⟨pure t,Ultrafilter.mem_pure.mpr r⟩
  have c (k) : IsClosed (D k) := ultrafilter_isClosed_basic _
  obtain ⟨p,e⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D l j
    (fun _ => (c _).isCompact) c
  refine ⟨p,fun k => Filter.mem_of_superset (mem_iInter.mp e k) fun t h => h.1,
    column_is.mpr (Filter.mem_of_superset (mem_iInter.mp e 0) fun t h => h.2)⟩

theorem column_cell (u : separatedAt b a) (e : p+p=p) : columnAt a p ∈ cells a :=
  ⟨(column_value a p).exists,(column_mul u p (high_unit u.1 e)).symm.trans (congrArg _ e)⟩

theorem column_after (u : separatedAt b a) (v : g ∈ cells a)
    (w : highDigits b r) (e : columnAt a r = g) (j : p ∈ range (fun s : Inside.Beta => s+r)) :
    columnAt a p ∘ g = columnAt a p := by
  obtain ⟨s,rfl⟩ := j
  rw [column_mul u _ w,e]
  exact congrArg (columnAt a s ∘ ·) v.2
end
end Lens

#print axioms Lens.column_mul
#print axioms Lens.column_lift
#print axioms Lens.column_cell
#print axioms Lens.column_after
