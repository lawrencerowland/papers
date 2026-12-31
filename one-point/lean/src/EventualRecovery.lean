import ErrorsByTime
/-! Recover every bank entry in the limit from fixed finite prefix votes. Neither the rate shortfall nor the onset of the error bound is supplied to the votes. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {A B : Bank} {i j n k m a b : ℕ} {q : Address}
variable {Y : Type} {R : Bank → ℕ → Y} {y x u : ℕ → Y}
variable {f s : ℕ → ℕ} {D : ℕ → Address}


def voteTimes (R : Bank → ℕ → Y) :=
  ∃ L : Address → ℕ → ℕ, (∀ q n, n < L q n) ∧
    ∀ A y, belowHalf y (R A) → ∀ q, ∃ k, ∀ n ≥ k, estimate R y (L q n) = answerAt A q

theorem votes (r : repeatedRead R) : voteTimes R := by
  choose a b l g h using r
  have d (q n) : a q n < b q n :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (g q n)
  refine ⟨b,fun q n => (l q n).trans_lt (d q n),?_⟩
  rintro A y ⟨c,_,m,e⟩ q
  refine ⟨max m (2*c),fun n p => ?_⟩
  have w : m ≤ b q n := by have := l q n;have := d q n;omega
  apply accurate (e _ w) _ (h q n)
  rw [← Nat.mul_assoc,mul_comm c]
  have u := Nat.mul_le_mul (show 2*c ≤ n by omega) (Nat.le_succ (a q n))
  exact u.trans_lt (lt_of_le_of_lt (Nat.le_add_right _ _) (g q n))

theorem unique_reading (v : voteTimes R) (d : belowHalf y (R A)) (e : belowHalf y (R B)) :
    A = B := by
  obtain ⟨L,_,t⟩ := v
  funext i a b
  obtain ⟨j,g⟩ := t _ _ d (i,a,b)
  obtain ⟨k,f⟩ := t _ _ e (i,a,b)
  exact (g _ (le_max_left j k)).symm.trans (f _ (le_max_right j k))

theorem arbitrarily_sparse (f : ℕ → ℕ) :
    ∃ s, gapsAbove f s ∧ StrictMono s ∧ voteTimes (fun A n => rawAt A (s n)) := by
  obtain ⟨s,d,e⟩ := sparse_schedule f
  exact ⟨_,d,gaps_increasing d,votes e⟩
end
end Lens

#print axioms Lens.votes
#print axioms Lens.unique_reading
#print axioms Lens.arbitrarily_sparse
