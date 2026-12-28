import ManyWindows
open Function Set
open scoped BigOperators
namespace BinaryDays
variable {a b c d i j k l m n r t u v : ℕ} {A H : Set ℕ}
variable {G : ℕ → Set ℕ} {p : ℕ → ℕ} {F : Finset ℕ}

/- Prescribe the initial value as 2^m - 1. All later summands
   together can include it once or even several times, up to the cap.
   Only the largest index of a later summand selects the target. -/
theorem fixed_first (g : ∀ i, thick (G i)) (o : m%2 = 1) :
    let d := 2^m-1
    d ∈ red ∧ ∃ x : ℕ → ℕ,
      (∀ i, d + ∑ j ∈ Finset.range i, x j < x i) ∧
      (∀ F : Finset ℕ, ∀ h : F.Nonempty, ∀ a, F.card + a ≤ 2^m →
        a*d + ∑ i ∈ F, x i ∈ red ∩ G (F.max' h)) := by
  intro d
  have r : 0 < 2^m := by positivity
  have z : ∀ n, 0 < n → n ≤ 2^m → n*d ∈ red := by
    intro n t q
    change weight (n*(2^m-1))%2 = 1
    rwa [repeated t q]
  obtain ⟨p,u⟩ := choose_all g (2^m*d)
  have b : d ≤ 2^m*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ 2^m by omega)
  refine ⟨by simpa using z 1 (by omega) r,fun i => d+p i,fun i => ?_,fun F h a q => ?_⟩
  · have t : (∑ j ∈ Finset.range i, (d+p j)) ≤ ∑ j ∈ Finset.range i, (2^m*d+p j) :=
      Finset.sum_le_sum fun j _ => Nat.add_le_add_right b _
    exact (lt_of_le_of_lt (Nat.add_le_add b t) (u i).1).trans_le (Nat.le_add_left _ _)
  rw [total,←Nat.add_assoc,←Nat.add_mul,Nat.add_comm a]
  have v := Nat.mul_le_mul_right d q
  refine ⟨?_,(u.step v h).1⟩
  change weight _%2 = 1
  rw [u.parity v]
  exact z _ (Nat.add_pos_left (Finset.card_pos.mpr h) a) q

theorem sharp (o : m%2 = 1) :
    (∃ x : ℕ → ℕ, x 0 = 2^m-1 ∧ ∀ F : Finset ℕ, F.Nonempty →
      F ⊆ Finset.range (2^m) → ∑ i ∈ F, x i ∈ red) ∧
    (∀ x : ℕ → ℕ, x 0 < 2^m → ∃ F : Finset ℕ, F.Nonempty ∧
      F ⊆ Finset.range (2^m+1) ∧ ∑ i ∈ F, x i ∉ red) := by
  constructor
  · refine ⟨fun _ => 2^m-1,rfl,fun F t d => ?_⟩
    simp only [Finset.sum_const,smul_eq_mul]
    change weight (F.card*(2^m-1))%2 = 1
    rwa [repeated (Finset.card_pos.mpr t) (m:=m) (by simpa using Finset.card_le_card d)]
  intro x h
  obtain ⟨F,w,b,k⟩ := no_extension x h
  exact ⟨F,w,fun i v => Finset.mem_range.mpr (Nat.lt_succ_of_le (b i v)),k⟩

end BinaryDays

#print axioms BinaryDays.fixed_first
#print axioms BinaryDays.sharp
