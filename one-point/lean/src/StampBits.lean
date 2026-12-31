import Mend
/-! A common translate of the single-digit colours must display every d-digit pattern at a bounded index. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {i j m n k d t : ℕ} {g h : Hue}

open scoped BigOperators

def reach (d : ℕ) := d + Fintype.card (Chips d)
def addressOf {d : ℕ} (w : Chips d) := d + (Fintype.equivFin (Chips d) w).val

theorem reach_low (w : Chips d) : d ≤ addressOf w := Nat.le_add_right _ _
theorem reach_high (w : Chips d) : addressOf w < reach d :=
  Nat.add_lt_add_left (Fin.isLt _) _

theorem address_inj (d : ℕ) : Injective (@addressOf d) := by
  intro u v e
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel e))

def badgeCode (d : ℕ) (g : Hue) : Chips d := ∑ w : Chips d, g (addressOf w) • w

theorem badgeCode_reads (e : take (reach d) g = take (reach d) h) :
    badgeCode d g = badgeCode d h := by
  exact Finset.sum_congr rfl fun w _ => by rw [(sees _).mp e _ (reach_high w)]

theorem badgeCode_cont (d : ℕ) : Continuous (badgeCode d) := by
  have a : badgeCode d = (fun w : Chips (reach d) => badgeCode d (pad w)) ∘ take (reach d) := by
    funext g
    exact badgeCode_reads (take_pad _).symm
  rw [a]
  exact continuous_of_discreteTopology.comp (take_cont _)

theorem badgeCode_add (d : ℕ) (g h : Hue) :
    badgeCode d (g+h) = badgeCode d g + badgeCode d h := by
  simp only [badgeCode,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem badgeCode_dot (w : Chips d) : badgeCode d (dot (addressOf w)) = w := by
  rw [badgeCode,Finset.sum_eq_single w]
  · simp [dot]
  · intro u _ e
    simp [dot,(address_inj d).ne e]
  · simp

theorem badgeCode_quiet (e : i < d) : badgeCode d (dot i) = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  simp [dot,ne_of_gt (e.trans_le (reach_low w))]

theorem badgeCode_all (g : Hue) (w : Chips d) :
    ∃ i < reach d, d ≤ i ∧ badgeCode d (g + dot i) = w := by
  let u := w - badgeCode d g
  exact ⟨_,reach_high u,reach_low u,by rw [badgeCode_add,badgeCode_dot];exact add_sub_cancel _ _⟩
end
end Lens

#print axioms Lens.reach_low
#print axioms Lens.reach_high
#print axioms Lens.address_inj
#print axioms Lens.badgeCode_reads
#print axioms Lens.badgeCode_cont
#print axioms Lens.badgeCode_add
#print axioms Lens.badgeCode_dot
#print axioms Lens.badgeCode_quiet
#print axioms Lens.badgeCode_all
