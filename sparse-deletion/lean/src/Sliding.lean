import BoxDensities
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter
variable {P Q : Vec r → Prop} {y z : Vec r} {e : Pick r}

/- Sliding an interval changes its mean by at most the relative
   length of the shift. The estimate does not depend on the origin. -/
variable {H : ℕ}

theorem slide_loss {g : ℕ → ℝ} (p : ∀ j, 0 ≤ g j) (b : ∀ j, g j ≤ 1)
    (h L : ℕ) :
    mean (fun j : Fin L => g j.val) ≤
      mean (fun j : Fin L => g (h+j.val)) + h/(L:ℝ) := by
  have k : ∑ j ∈ Finset.range h, g j ≤ (h:ℝ) := by
    simpa using Finset.sum_le_sum (s:=Finset.range h) (fun j _ => b j)
  have e : (∑ j ∈ Finset.range L, g j) ≤ ∑ j ∈ Finset.range (h+L), g j := by
    rw [Nat.add_comm,Finset.sum_range_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => p _))
  rw [Finset.sum_range_add,add_comm] at e
  unfold mean
  rw [Fintype.card_fin,Fin.sum_univ_eq_sum_range g L,
    Fin.sum_univ_eq_sum_range (fun j => g (h+j)) L,←add_div]
  exact div_le_div_of_nonneg_right (e.trans (add_le_add_left k _)) (by positivity)

theorem slide [NeZero H] {g : ℕ → ℝ} (p : ∀ j, 0 ≤ g j) (b : ∀ j, g j ≤ 1)
    (m L : ℕ) :
    mean (fun j : Fin L => g (m+j.val)) ≤
      mean (fun j : Fin L => mean (fun i : Fin H => g (m+j.val+i.val))) + H/(L:ℝ) := by
  rw [mean_switch]
  suffices t : mean (fun j : Fin L => g (m+j.val)) - H/(L:ℝ) ≤
      mean (fun i : Fin H => mean (fun j : Fin L => g (m+j.val+i.val))) from sub_le_iff_le_add.mp t
  apply le_mean
  intro i
  have t := slide_loss (g:=fun j => g (m+j)) (fun _ => p _) (fun _ => b _) i.val L
  rw [sub_le_iff_le_add]
  refine t.trans (add_le_add ?_ (div_le_div_of_nonneg_right (by exact_mod_cast i.isLt.le)
    (by positivity)))
  apply mean_mono
  intro j
  rw [← Nat.add_assoc,Nat.add_right_comm]

theorem slide_small (H : ℕ) (p : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, 0 < L ∧ H / (L:ℝ) ≤ ε := by
  obtain ⟨M,h⟩ := exists_nat_gt ((H:ℝ)/ε)
  filter_upwards [eventually_gt_atTop M] with L l
  have z : 0 < L := by omega
  refine ⟨z,le_of_lt ((div_lt_iff' (by exact_mod_cast z : (0:ℝ)<L)).mpr ?_)⟩
  exact (div_lt_iff p).mp (h.trans (by exact_mod_cast l))

end FiniteSums

#print axioms FiniteSums.slide_loss
#print axioms FiniteSums.slide
#print axioms FiniteSums.slide_small
