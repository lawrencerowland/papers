import BadgeBits
/-! Factors of bounded length use the offset and summaries of two consecutive aligned blocks. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {s v : Dressed} {i j n k r d t u : ℕ} {g h a b : Hue}
variable {F : RowLabel → RowLabel}

def badgeChunk (k t : ℕ) := sequenceOf (bare seedLabel) (2^k * t)
def windowCode (k r t : ℕ) : Fin (2^k) × BitLabel r × BitLabel r :=
  (⟨t % 2^k,Nat.mod_lt _ (pow_pos (by decide) _)⟩,
   summaryAt r (badgeChunk k (t / 2^k)),summaryAt r (badgeChunk k (t / 2^k+1)))

theorem shows_bit (t : ℕ) : pinWord t = seenBadge (sequenceOf (bare seedLabel) t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pinWord,pinRead,seenBadge,decide_eq_true_eq,baseRow,smallerLamp,rowLamp,
    lightCut,mem_inter_iff,mem_compl_iff,mem_setOf_eq,showBadge,row_advance,Nat.add_zero,not_not]

theorem inside_chunk (l : i < 2^k) (t : ℕ) :
    pinWord (2^k*t+i) = seenBadge (sequenceOf (badgeChunk k t) i) := by
  obtain ⟨F,_,h⟩ := chunk_word k t
  have g := h 0 (pow_pos (by decide) _) (bare seedLabel)
  rw [Nat.add_zero,seq_zero] at g
  rw [shows_bit,badgeChunk,g,h i l]

theorem same_window (e : windowCode k r t = windowCode k r u)
    (d : k ≤ r*r) (l : i < 2^k) : pinWord (t+i) = pinWord (u+i) := by
  simp only [windowCode,Prod.mk.injEq,Fin.mk.injEq] at e
  let m := 2^k
  have a := Nat.div_add_mod t m
  have b := Nat.div_add_mod u m
  have g : t % m = u % m := e.1
  have h : t % m < m := Nat.mod_lt _ (pow_pos (by decide) _)
  change i < m at l
  by_cases z : t % m + i < m
  · rw [show t+i = m*(t/m)+(t%m+i) by omega,show u+i = m*(u/m)+(t%m+i) by omega,
      inside_chunk z,inside_chunk z]
    exact same_summary z d e.2.1
  · have j : t % m + i - m < m := by omega
    rw [show t+i = m*(t/m+1)+(t%m+i-m) by rw [Nat.mul_add,Nat.mul_one];omega,
      show u+i = m*(u/m+1)+(t%m+i-m) by rw [Nat.mul_add,Nat.mul_one];omega,
      inside_chunk j,inside_chunk j]
    exact same_summary j d e.2.2
end
end Lens

#print axioms Lens.shows_bit
#print axioms Lens.inside_chunk
#print axioms Lens.same_window
