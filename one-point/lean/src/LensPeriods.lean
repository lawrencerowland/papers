import Instructions
/-! The duration of the common list can be increased by any number of complete cycles. The periods always divide the next period. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}

abbrev Listing (k : ℕ) := Short k × Chips (k+1) × Chips k

def size (k : ℕ) := Fintype.card (Listing k)
theorem size_pos (k : ℕ) : 0 < size k := Fintype.card_pos

class Layout where
  extra : ℕ → ℕ → ℕ

variable [Layout]

def offset (k m : ℕ) := 4 + size k * (Layout.extra k m + 1)
def p : ℕ → ℕ
  | 0 => 1
  | k+1 => p k * (offset k (p k)+1)
def last (k : ℕ) := offset k (p k)
def whenCheck (k : ℕ) := p k * last k

theorem last_bound (k : ℕ) : size k + 4 ≤ last k := by
  rw [last,offset,Nat.mul_succ,Nat.add_comm (size k) 4]
  exact Nat.add_le_add (le_refl _) (Nat.le_add_left _ _)

theorem beyond (k : ℕ) : 4 < last k := by have := size_pos k;have := last_bound k;omega

theorem period (k : ℕ) : p (k+1) = p k * (last k+1) := by rw [p];rfl

theorem grows (k : ℕ) : k < p k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [period]
    have w := Nat.mul_le_mul_left (p k) (show 2 ≤ last k+1 by have := beyond k;omega)
    omega

theorem pos (k : ℕ) : 0 < p k := (Nat.zero_le k).trans_lt (grows k)

theorem expands : StrictMono p := strictMono_nat_of_lt_succ fun k => by
  rw [period]
  have w := Nat.mul_le_mul_left (p k) (show 2 ≤ last k+1 by have := beyond k;omega)
  have := pos k
  omega

theorem divides (e : k ≤ l) : p k ∣ p l := by
  induction l,e using Nat.le_induction with
  | base => exact dvd_refl _
  | succ l _ ih => rw [period];exact dvd_mul_of_dvd_left ih _

theorem room (e : j ≤ last k) : p k * j + p k ≤ p (k+1) := by
  rw [period,←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ e)

theorem bracket (d : 0 < t) : ∃ k : ℕ, p k ≤ t ∧ t < p (k+1) := by
  by_contra z
  have b (k : ℕ) : p k ≤ t := by
    induction k with
    | zero => exact d
    | succ k ih => exact le_of_not_gt fun b => z ⟨k,ih,b⟩
  exact (grows t).not_le (b t)

end
end Lens

#print axioms Lens.size_pos
#print axioms Lens.last_bound
#print axioms Lens.beyond
#print axioms Lens.period
#print axioms Lens.grows
#print axioms Lens.pos
#print axioms Lens.expands
#print axioms Lens.divides
#print axioms Lens.room
#print axioms Lens.bracket
