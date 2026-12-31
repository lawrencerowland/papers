import EveryRightTest
import LampLogic
/-! The smaller lamp is read on an ordinary uniformly recurrent binary word. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter


def pinRead (x : RowState) : Word := fun t => decide (rowStep^[t] x ∈ smallerLamp)
def pinWord := pinRead baseRow

theorem pin_cont : Continuous pinRead :=
  continuous_pi fun t => (chooseBit small_lamp_clopen).comp (rowStep_cont.iterate t)

theorem pin_start : pinWord 0 = false :=
  Bool.eq_false_iff.mpr fun h => row_dark (show baseRow ∈ smallerLamp from
    of_decide_eq_true h).1

theorem pin_days : days pinWord = Diary rowStep baseRow smallerLamp := by
  ext t
  simp only [days,Diary,pinWord,pinRead,mem_setOf,decide_eq_true_eq]

theorem pin_read_later (t i : ℕ) : pinRead (rowStep^[t] baseRow) i = pinWord (t+i) := by
  simp only [pinRead,pinWord,←iterate_add_apply,Nat.add_comm i t]

theorem pin_recur : Uniform pinWord := by
  intro k
  have b := (PiNat.isOpen_cylinder _ pinWord k).preimage pin_cont
  apply (bounded row_minimal rowStep_cont baseRow b
    ⟨baseRow,PiNat.self_mem_cylinder _ _⟩).weaken
  rintro t ⟨_,h⟩ i p
  rw [←pin_read_later]
  exact h _ p

theorem recurrent_diary :
    ∃ w : Word, Uniform w ∧ w 0 = false ∧ Inside.RightSide.hyper (positiveDates (days w)) ∧
      Inside.Strong (positiveDates (days w)) ∧ days w ∉ central := by
  refine ⟨pinWord,pin_recur,pin_start,?_⟩
  rw [pin_days]
  exact ⟨one_right,strong_diary,fails_diary⟩
end
end Lens

#print axioms Lens.pin_cont
#print axioms Lens.pin_start
#print axioms Lens.pin_days
#print axioms Lens.pin_read_later
#print axioms Lens.pin_recur
#print axioms Lens.recurrent_diary
