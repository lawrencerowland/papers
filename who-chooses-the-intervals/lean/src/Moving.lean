import LongRuns
open Function Set
open scoped BigOperators
namespace BinaryDays
variable {a b c d i j k l m n r t u v : ℕ} {A H : Set ℕ}
variable {G : ℕ → Set ℕ} {p : ℕ → ℕ} {F : Finset ℕ}

def build (G : ℕ → Set ℕ) (k : ℕ) (p : ℕ → ℕ) :=
  ∀ i, pad (G i) (k + ∑ j ∈ Finset.range i, (k + p j)) (p i)

theorem choose_all (g : ∀ i, thick (G i)) (k : ℕ) : ∃ p, build G k p := by
  choose f h using fun i => padding (g i)
  let B : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) k (fun i b => b + (k + f i b))
  let p := fun i => f i (B i)
  have e : ∀ i, k + ∑ j ∈ Finset.range i, (k + p j) = B i := by
    intro i
    induction i with
    | zero => simp [B]
    | succ i ih =>
      rw [Finset.sum_range_succ,←Nat.add_assoc,ih]
  exact ⟨p,fun i => by rw [e]; exact h i (B i)⟩

theorem below (t : F.Nonempty) : F.erase (F.max' t) ⊆ Finset.range (F.max' t) := by
  intro i w
  obtain ⟨n,b⟩ := Finset.mem_erase.mp w
  exact Finset.mem_range.mpr (lt_of_le_of_ne (F.le_max' i b) n)

theorem build.step (s : build G k p) (b : u ≤ k) (t : F.Nonempty) :
    (u + ∑ i ∈ F, p i) ∈ G (F.max' t) ∧
    weight (u + ∑ i ∈ F, p i) % 2 = weight (u + ∑ i ∈ F.erase (F.max' t), p i) % 2 := by
  rw [← Finset.sum_erase_add F p (F.max'_mem t),←Nat.add_assoc]
  exact (s _).2 _ (Nat.add_le_add b
    ((Finset.sum_le_sum_of_subset (f:=p) (below t)).trans
      (Finset.sum_le_sum (fun _ _ => Nat.le_add_left _ _))))

theorem build.parity (s : build G k p) (b : u ≤ k) (F : Finset ℕ) :
    weight (u + ∑ i ∈ F, p i) % 2 = weight u % 2 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|t
    · simp [h]
    exact (s.step b t).2.trans (ih _ (Finset.erase_ssubset (F.max'_mem t)))

theorem build.increasing (s : build G k p) : StrictMono p := by
  intro i j h
  have b : p i ≤ ∑ u ∈ Finset.range j, p u :=
    Finset.single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
  have e := (s j).1
  simp only [Finset.sum_add_distrib] at e
  omega

end BinaryDays

#print axioms BinaryDays.choose_all
#print axioms BinaryDays.below
#print axioms BinaryDays.build.step
#print axioms BinaryDays.build.parity
#print axioms BinaryDays.build.increasing
