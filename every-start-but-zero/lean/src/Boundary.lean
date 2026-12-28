import Returning
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

open scoped BigOperators

/- A second obstruction expressed purely in terms of positive
   finite sums. The first term fixes a modulus. Among consecutive
   partial sums of the tail, two have the same remainder. -/
def containsFS (A : Set ℕ) :=
  ∃ v : ℕ → ℕ, (∀ i, 0 < v i) ∧
    ∀ F : Finset ℕ, F.Nonempty → (∑ i in F, v i) ∈ A

theorem partial_sums {v : ℕ → ℕ} (g : 0 < b) :
    ∃ i j, i < j ∧ (∑ t in Finset.range i, v (t+1)) % b = (∑ t in Finset.range j, v (t+1)) % b := by
  let f : ℕ → ℕ := fun n => (∑ t in Finset.range n, v (t+1)) % b
  have c : (Finset.range b).card < (Finset.range (b+1)).card := by simp
  obtain ⟨i,_,j,_,l,h⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to c (f:=f)
      (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ g))
  rcases lt_or_gt_of_ne l with a|a
  · exact ⟨i,j,a,h⟩
  exact ⟨j,i,a,h.symm⟩

theorem tail_multiple (v : ℕ → ℕ) (g : 0 < b) :
    ∃ F : Finset ℕ, F.Nonempty ∧ 0 ∉ F ∧ b ∣ ∑ i in F, v i := by
  obtain ⟨i,j,h,e⟩ := partial_sums (v:=v) g
  let G := Finset.Ico i j
  let F := G.image (fun t => t+1)
  have a : i+1 ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,h⟩,rfl⟩
  refine ⟨F,⟨_,a⟩,?_,?_⟩
  · intro w
    obtain ⟨t,_,p⟩ := Finset.mem_image.mp w
    omega
  have l : (∑ i in F, v i) = ∑ i in G, v (i+1) :=
    Finset.sum_image (fun x _ y _ u => Nat.add_right_cancel u)
  rw [l]
  have k := Finset.sum_range_add_sum_Ico (fun t => v (t+1)) h.le
  have d : (∑ t in Finset.range i, v (t+1)) +
      (∑ t in G, v (t+1)) = ∑ t in Finset.range j, v (t+1) := k
  rw [← d] at e
  exact Nat.modEq_zero_iff_dvd.mp (show Nat.ModEq b (∑ t in G, v (t+1)) 0 from
    Nat.ModEq.add_left_cancel' (∑ t in Finset.range i, v (t+1)) (by simpa [Nat.ModEq] using e.symm))

theorem excludes_FS : ¬containsFS redDays := by
  rintro ⟨v,_,p⟩
  have q := p {0} ⟨0,by simp⟩
  rw [Finset.sum_singleton] at q
  obtain ⟨b,l,h⟩ := clash q
  obtain ⟨F,w,e,d⟩ := tail_multiple v l
  apply h _ d (p F w)
  have z := p (insert 0 F) ⟨0,Finset.mem_insert_self ..⟩
  rw [Finset.sum_insert e, Nat.add_comm] at z
  exact z

end DayZero

#print axioms DayZero.partial_sums
#print axioms DayZero.tail_multiple
#print axioms DayZero.excludes_FS
