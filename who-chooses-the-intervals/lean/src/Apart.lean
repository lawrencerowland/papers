import Moving
open Function Set
open scoped BigOperators
namespace BinaryDays
variable {a b c d i j k l m n r t u v : ℕ} {A H : Set ℕ}
variable {G : ℕ → Set ℕ} {p : ℕ → ℕ} {F : Finset ℕ}

def dominates (x : ℕ → ℕ) :=
  ∀ j, (∑ i ∈ Finset.range j, x i) < x j

theorem build.dominates (s : build G k p) (w : d ≤ k) :
    BinaryDays.dominates (fun i => d+p i) := by
  intro j
  have h := s j |>.1
  have q : (∑ i ∈ Finset.range j, (d+p i)) ≤ ∑ i ∈ Finset.range j, (k+p i) :=
    Finset.sum_le_sum fun i _ => Nat.add_le_add_right w _
  dsimp only
  omega

theorem larger {J : Finset ℕ} (s : dominates p) (t : j ∈ J)
    (h : ∀ i ∈ F, i < j) : ∑ i ∈ F, p i < ∑ i ∈ J, p i :=
  lt_of_le_of_lt (Finset.sum_le_sum_of_subset (f:=p)
    (show F ⊆ Finset.range j from fun i u => Finset.mem_range.mpr (h i u)))
    ((s j).trans_le (Finset.single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) t))

theorem apart {J : Finset ℕ} (s : dominates p) (q : Disjoint F J) (u : (F ∪ J).Nonempty) :
    ∑ i ∈ F, p i ≠ ∑ i ∈ J, p i := by
  let j := (F ∪ J).max' u
  have a : ∀ i ∈ F ∪ J, i ≤ j := fun _ h => Finset.le_max' _ _ h
  rcases Finset.mem_union.mp ((F ∪ J).max'_mem u) with f | w
  · apply ne_of_gt (larger s (j:=j) f _)
    intro i y
    exact lt_of_le_of_ne (a i (Finset.mem_union_right _ y)) fun e =>
      Finset.disjoint_left.mp q (e.symm ▸ f : i ∈ F) y
  apply ne_of_lt (larger s (j:=j) w _)
  intro i y
  exact lt_of_le_of_ne (a i (Finset.mem_union_left _ y)) fun e =>
    Finset.disjoint_left.mp q y (e.symm ▸ w : i ∈ J)

theorem unique_sums (s : dominates p) :
    Injective (fun F : Finset ℕ => ∑ i ∈ F, p i) := by
  intro F J h
  have u : Disjoint (F \ J) (J \ F) := by
    simp only [Finset.disjoint_left,Finset.mem_sdiff]
    exact fun _ x y => x.2 y.1
  have e : (∑ i ∈ F \ J, p i) = ∑ i ∈ J \ F, p i := by
    have a := Finset.sum_sdiff (f:=p) (Finset.inter_subset_left F J)
    have b := Finset.sum_sdiff (f:=p) (Finset.inter_subset_right F J)
    rw [show F \ (F ∩ J) = F \ J by ext;simp] at a
    rw [show J \ (F ∩ J) = J \ F by ext;simp] at b
    exact Nat.add_right_cancel ((a.trans h).trans b.symm)
  ext i
  constructor
  · intro y
    by_contra w
    exact apart s u ⟨i,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨y,w⟩)⟩ e
  intro y
  by_contra w
  exact apart s u ⟨i,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨y,w⟩)⟩ e

end BinaryDays

#print axioms BinaryDays.build.dominates
#print axioms BinaryDays.larger
#print axioms BinaryDays.apart
#print axioms BinaryDays.unique_sums
