import BinaryWeight
open Function Set
open scoped BigOperators
namespace BinaryDays
variable {a b c d i j k l m n r t u v : ℕ} {A H : Set ℕ}

def IP (A : Set ℕ) :=
  ∃ x : ℕ → ℕ, ∀ F : Finset ℕ, F.Nonempty → ∑ i ∈ F, x i ∈ A

theorem hit_zero (x : ℕ → ℕ) (h : 0 < m) :
    ∃ F : Finset ℕ, F.Nonempty ∧ 0 ∉ F ∧
      (∀ i ∈ F, i ≤ m) ∧ m ∣ ∑ j ∈ F, x j := by
  let P := fun n => ∑ i ∈ Finset.range (n+1), x i
  let f := fun t : Fin (m+1) => (⟨P t.val % m,Nat.mod_lt _ h⟩ : Fin m)
  obtain ⟨s,t,b,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have o : ∃ i j, i < j ∧ j ≤ m ∧ P i % m = P j % m := by
    have p : P s.val % m = P t.val % m := congrArg Fin.val e
    have n : s.val ≠ t.val := fun k => b (Fin.ext k)
    rcases lt_or_gt_of_ne n with d|d
    · exact ⟨s.val,t.val,d,by omega,p⟩
    exact ⟨t.val,s.val,d,by omega,p.symm⟩
  obtain ⟨i,j,d,u,r⟩ := o
  let F := Finset.range (j+1) \ Finset.range (i+1)
  have a : (∑ n ∈ F, x n) + P i = P j :=
    Finset.sum_sdiff (Finset.range_mono (by omega))
  refine ⟨F,⟨j,by simp [F];omega⟩,by simp [F],?_,?_⟩
  · intro n w
    have z := Finset.mem_range.mp (Finset.mem_sdiff.mp w).1
    omega
  have s := Nat.div_add_mod (P i) m
  have t := Nat.div_add_mod (P j) m
  refine ⟨P j/m-P i/m,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem obstruction (a : n < 2^m)
    (h : 2^m ∣ t) (p : n ∈ red) (q : t ∈ red) : n+t ∉ red := by
  obtain ⟨j,rfl⟩ := h
  change weight n % 2 = 1 at p
  change weight (2^m*j) % 2 = 1 at q
  rw [multiple] at q
  change weight (n+2^m*j) % 2 ≠ 1
  rw [join a]
  omega

/- The length of the finite obstruction depends on the first value. -/
theorem no_extension (x : ℕ → ℕ) (h : x 0 < 2^m) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i ∈ F, i ≤ 2^m) ∧ ∑ i ∈ F, x i ∉ red := by
  by_contra! a
  obtain ⟨F,w,d,z,e⟩ := hit_zero x (m:=2^m) (by positivity)
  have g : x 0 ∈ red := by simpa using a {0} (by simp) (by simp)
  have q := a F w z
  have p := a (insert 0 F) (by simp) (by simpa using z)
  rw [Finset.sum_insert d] at p
  exact obstruction h e g q p

theorem not_IP : ¬IP red := by
  rintro ⟨x,h⟩
  obtain ⟨F,f,_,u⟩ := no_extension x
    (Nat.lt_trans (Nat.lt_succ_self _) (grow (x 0+1)))
  exact u (h F f)

end BinaryDays

#print axioms BinaryDays.hit_zero
#print axioms BinaryDays.obstruction
#print axioms BinaryDays.no_extension
#print axioms BinaryDays.not_IP
