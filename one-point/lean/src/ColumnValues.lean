import GridAnswer
/-! A finite transformation at every positive position. A sufficiently long run of separating zero digits makes concatenation multiply these transformations. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {Q : Type} [Finite Q] {f g h : Q → Q} {b n m k : ℕ}
variable {p q r : Inside.Beta} {L R : Set Inside.Beta} {A : Inside.Days}
variable {a : ℕ+ → Q → Q} {V : Set (Q → Q)}

def highDigits (b : ℕ) (p : Inside.Beta) :=
  ∀ k : ℕ, {t : ℕ+ | b^k ∣ t.val} ∈ p

def separatedAt (b : ℕ) (a : ℕ+ → Q → Q) :=
  1 < b ∧ (∀ n : ℕ+, ∃ k : ℕ, ∀ t : ℕ+, b^k ∣ t.val → a (n+t) = a n ∘ a t) ∧
  ∀ n : ℕ+, ∀ k : ℕ, ∃ t : ℕ+, b^k ∣ t.val ∧ a t = a n

def columnAt (a : ℕ+ → Q → Q) (p : Inside.Beta) := choose (Inside.value p a)

def cells (a : ℕ+ → Q → Q) := {f ∈ range a | f ∘ f = f}

theorem high_closed (b : ℕ) : IsClosed {p | highDigits b p} := by
  have g : {p | highDigits b p} =
      ⋂ k : ℕ, {p : Inside.Beta | {t : ℕ+ | b^k ∣ t.val} ∈ p} := by
    ext; simp [highDigits]
  rw [g]
  exact isClosed_iInter fun _ => ultrafilter_isClosed_basic _

theorem high_plus (v : highDigits b p) (w : highDigits b q) : highDigits b (p+q) := by
  intro k
  change ∀ᶠ t : ℕ+ in p+q, b^k ∣ t.val
  rw [Ultrafilter.eventually_add]
  exact (show ∀ᶠ t : ℕ+ in p, b^k ∣ t.val from v k).mono fun u j =>
    (show ∀ᶠ t : ℕ+ in q, b^k ∣ t.val from w k).mono fun t i => dvd_add j i

theorem high_unit (u : 1 < b) (e : p+p=p) : highDigits b p :=
  fun _ => Inside.divisibility e (pow_pos (by omega) _)

theorem column_value (a : ℕ+ → Q → Q) (p : Inside.Beta) :
    ∀ᶠ n : ℕ+ in p, a n = columnAt a p := choose_spec (Inside.value p a)

theorem column_is : columnAt a p = f ↔ {n : ℕ+ | a n = f} ∈ p := by
  refine ⟨fun h => h ▸ column_value a p,fun v => ?_⟩
  obtain ⟨_,r,d⟩ := ((column_value a p).and (show ∀ᶠ n : ℕ+ in p, a n = f from v)).exists
  exact r.symm.trans d

theorem column_closed (a : ℕ+ → Q → Q) (V : Set (Q → Q)) :
    IsClosed {p | columnAt a p ∈ V} := by
  have g : {p | columnAt a p ∈ V} =
      {p : Inside.Beta | {n : ℕ+ | a n ∈ V} ∈ p} := by
    ext p
    refine ⟨fun h => (column_value a p).mono fun n l => l.symm ▸ h,fun w => ?_⟩
    obtain ⟨_,l,r⟩ := ((column_value a p).and (show ∀ᶠ n : ℕ+ in p, a n ∈ V from w)).exists
    exact (l ▸ r : columnAt a p ∈ V)
  rw [g]
  exact ultrafilter_isClosed_basic _
end
end Lens

#print axioms Lens.high_closed
#print axioms Lens.high_plus
#print axioms Lens.high_unit
#print axioms Lens.column_value
#print axioms Lens.column_is
#print axioms Lens.column_closed
