import RowSteps
/-! Use only strictly higher digits to adjust each output. This is a finite instruction. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}

def upperChips (j : ℕ) (w : Chips n) : Chips n :=
  fun l => if j < l.val then w l else 0

def correction (v : Fin n → Chips n) (j : Fin n) (w : Chips n) : Digit :=
  if e : ∃ i, upperChips j.val (v i) = w then
    tailBits (choose e).val j.val - v (choose e) j else 0

def snap (v : Fin n → Chips n) (g : Hue) : Hue :=
  fun j => g j + if e : j < n then
    correction v ⟨j,e⟩ (upperChips j (take n g)) else 0

theorem snap_cont (v : Fin n → Chips n) : Continuous (snap v) := by
  apply continuous_pi
  intro j
  apply (continuous_apply j).add
  by_cases e : j < n
  · simp only [dif_pos e]
    exact (continuous_of_discreteTopology (f:=fun w => correction v ⟨j,e⟩
      (upperChips j w))).comp (take_cont n)
  · simp only [dif_neg e]
    exact continuous_const

theorem snap_last (v : Fin n → Chips n) (d : lastDiff k g h) :
    lastDiff k (snap v g) (snap v h) := by
  have a : ∀ j, k ≤ j → upperChips j (take n g) = upperChips j (take n h) := by
    intro j b
    funext l
    by_cases e : j < l.val
    · simp [upperChips,e,take_at,d.2 _ (lt_of_le_of_lt b e)]
    · simp [upperChips,e]
  constructor
  · simp only [snap,a k le_rfl]
    exact fun e => d.1 (add_right_cancel e)
  · intro j v
    simp [snap,d.2 j v,a j v.le]

def chosenPins (n : ℕ) (F : RowLabel → RowLabel) (i : Fin n) :=
  take n (F (pin i.val)).2.2

theorem common_adjustment (f : Motion F) (i b j : Fin n) (e : i.val < b.val)
    (u : upperChips j.val (chosenPins n F i) = upperChips j.val (chosenPins n F b)) :
    tailBits i.val j.val - chosenPins n F i j =
    tailBits b.val j.val - chosenPins n F b j := by
  have t := pin_last e
  have p := f.last (pin i.val) (pin b.val) b.val t
  rcases lt_trichotomy j.val b.val with a|a|a
  · have eq := congrFun u b
    simp only [upperChips,if_pos a,chosenPins,take_at] at eq
    exact (p.1 eq).elim
  · have v : ∀ a b c d : Digit, a ≠ b → c ≠ d → a-c = b-d := by decide
    rw [Fin.ext a]
    exact v _ _ _ _ t.1 p.1
  · exact congrArg₂ (· - ·) (t.2 _ a) (p.2 _ a)

theorem snap_pins (f : Motion F) (i : Fin n) :
    take n (snap (chosenPins n F) (F (pin i.val)).2.2) = take n (tailBits i.val) := by
  funext j
  have p : ∃ k, upperChips j.val (chosenPins n F k) =
      upperChips j.val (take n (F (pin i.val)).2.2) := ⟨i,rfl⟩
  have h : tailBits (choose p).val j.val - chosenPins n F (choose p) j =
      tailBits i.val j.val - chosenPins n F i j := by
    rcases lt_trichotomy (choose p).val i.val with a|a|a
    · exact common_adjustment f _ _ _ a (choose_spec p)
    · rw [Fin.ext a]
    · exact (common_adjustment f _ _ _ a (choose_spec p).symm).symm
  rw [take_at,snap,dif_pos j.isLt,correction,dif_pos p,h]
  exact add_sub_cancel _ _
end
end Lens

#print axioms Lens.snap_cont
#print axioms Lens.snap_last
#print axioms Lens.common_adjustment
#print axioms Lens.snap_pins
