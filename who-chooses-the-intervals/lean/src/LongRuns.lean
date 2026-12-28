import BinaryWeight
open Function Set
open scoped BigOperators
namespace BinaryDays
variable {a b c d i j k l m n r t u v : ℕ} {A H : Set ℕ}

/- This is the translate definition of thickness on (ℕ,+). -/
def thick (H : Set ℕ) := ∀ F : Finset ℕ, ∃ s, ∀ i ∈ F, i+s ∈ H

theorem interval (t : thick H) (L : ℕ) :
    ∃ s, ∀ n, s ≤ n → n < s+L → n ∈ H := by
  obtain ⟨s,z⟩ := t (Finset.range L)
  exact ⟨s,fun n d h => by
    have b := z (n-s) (Finset.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel d] at b⟩

/- A multiple of 2^j with an even weight inside a prescribed short
   interval. The two available upper parts differ in their last bit. -/
theorem even_choice (s j : ℕ) :
    ∃ u, s < 2^j*u ∧ 2^j*u ≤ s+3*2^j ∧ weight u % 2 = 0 := by
  let P := 2^j
  let w := s/(P*2)+1
  have p : 0 < P := by dsimp only [P];positivity
  have a : s < P*2*w := Nat.lt_mul_div_succ _ (by positivity)
  have b : P*2*w ≤ s+P*2 := by
    dsimp only [w]
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  by_cases e : weight w % 2 = 0
  · refine ⟨2*w,?_,?_,?_⟩
    · exact (Nat.mul_assoc P 2 w) ▸ a
    · change P*(2*w) ≤ s+3*P
      rw [←Nat.mul_assoc]
      omega
    rwa [count (2*w),show (2*w)%2 = 0 by omega,
      show (2*w)/2 = w by omega,Nat.zero_add]
  refine ⟨2*w+1,?_,?_,?_⟩
  · change s < P*(2*w+1)
    rw [Nat.mul_add,←Nat.mul_assoc,mul_one]
    omega
  · change P*(2*w+1) ≤ s+3*P
    rw [Nat.mul_add,←Nat.mul_assoc,mul_one]
    omega
  rw [count (2*w+1),show (2*w+1)%2 = 1 by omega,
    show (2*w+1)/2 = w by omega]
  omega

def pad (H : Set ℕ) (b p : ℕ) :=
  b < p ∧ ∀ u ≤ b, u+p ∈ H ∧ weight (u+p) % 2 = weight u % 2

theorem padding (t : thick H) (b : ℕ) : ∃ p, pad H b p := by
  obtain ⟨s,h⟩ := interval t (3*2^b+2*b+1)
  obtain ⟨v,a,d,e⟩ := even_choice (s+b) b
  refine ⟨2^b*v,by omega,fun u z => ⟨h _ (by omega) (by omega),?_⟩⟩
  rw [join (lt_of_le_of_lt z (grow b))]
  omega

end BinaryDays

#print axioms BinaryDays.interval
#print axioms BinaryDays.even_choice
#print axioms BinaryDays.padding
