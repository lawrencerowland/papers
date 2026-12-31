import OneRightIdeal
import LimitedOrders
/-! For one aligned block it suffices to know the initial reading and one linear functional of the colour per badge size. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {s v : Dressed} {i j n k r d t u : ℕ} {g h a b : Hue}
variable {F : RowLabel → RowLabel}

def dyeBit (d : ℕ) (g : Hue) := pad (badgeCode d g) 0
def seenBadge (s : Dressed) : Bool := decide (s.1.1 = true ∧ s.2.val 0 = 0)
def sizeAt (j : ℕ) := (choose menu_exists j).1 + 1
abbrev BitLabel (r : ℕ) := Bool × Digit × Chips r
def summaryAt (r : ℕ) (s : Dressed) : BitLabel r :=
  (s.1.1,s.2.val 0,fun j => dyeBit (sizeAt j.val) s.1.2.1)

theorem single_dye (d : ℕ) (g : Hue) : (badge d g).val 0 = 0 ↔ dyeBit d g = 0 := by
  unfold badge face dyeBit
  split
  · rfl
  · next z => simp [litBadge,dot,z]

theorem dye_add (d : ℕ) (g h : Hue) : dyeBit d (g+h) = dyeBit d g + dyeBit d h := by
  simp only [dyeBit,badgeCode_add,pad]
  split <;> simp

theorem dye_effect (e : g - h = a - b) (u : dyeBit d a = dyeBit d b) :
    dyeBit d g = dyeBit d h := by
  have w := congrArg (dyeBit d) (sub_eq_sub_iff_add_eq_add.mp e)
  rw [dye_add,dye_add,u,add_comm (dyeBit d b)] at w
  exact add_right_cancel w

theorem few_sizes (l : i < k) (u : k ≤ r*r) : i.unpair.1 < r := by
  have v : ∀ a b : ℕ, a*a ≤ Nat.pair a b := by
    intro a b
    rw [Nat.pair]
    split
    · next g => exact (Nat.mul_le_mul g.le g.le).trans (Nat.le_add_right _ _)
    · omega
  have h := v i.unpair.1 i.unpair.2
  rw [Nat.pair_unpair] at h
  exact lt_of_not_ge fun z => (l.trans_le u).not_le ((Nat.mul_le_mul z z).trans h)

theorem same_summary (l : t < 2^k) (d : k ≤ r*r) (a : summaryAt r s = summaryAt r v) :
    seenBadge (sequenceOf s t) = seenBadge (sequenceOf v t) := by
  simp only [summaryAt,Prod.mk.injEq] at a
  by_cases z : t=0
  · rw [z,seq_zero,seq_zero]
    simp only [seenBadge,a.1,a.2.1]
  obtain ⟨i,j,_,F,f,h⟩ := least_order (Nat.pos_of_ne_zero z) l
  have w : dyeBit (readSize i) s.1.2.1 = dyeBit (readSize i) v.1.2.1 :=
    congrFun a.2.2 ⟨_,few_sizes j d⟩
  rw [seq_short s l,seq_short v l,h,h]
  simp only [seenBadge,printBadge,f.same _ _ a.1,single_dye,
    dye_effect (f.colour _ _ a.1) w]
end
end Lens

#print axioms Lens.single_dye
#print axioms Lens.dye_add
#print axioms Lens.dye_effect
#print axioms Lens.few_sizes
#print axioms Lens.same_summary
