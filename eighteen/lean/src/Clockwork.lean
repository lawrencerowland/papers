/-! Integer age and trailing count. On a hit the age resets
precisely when the preceding two sites were hits. -/
namespace Eighteen

structure Clock where
  age : Nat
  tail : Nat
  deriving DecidableEq, Repr

def reset : Clock := ⟨0,2⟩

def advance (s : Clock) (b : Bool) : Clock :=
  if b then if s.tail = 2 then reset else ⟨s.age+1,s.tail+1⟩
  else ⟨s.age+1,0⟩

def plausible (s : Clock) : Prop :=
  s = reset ∨ (s.tail < s.age ∧ s.tail ≤ 2)

def live (g : Nat) (s : Clock) : Prop :=
  plausible s ∧ s.age+3 ≤ g+s.tail

def worse (a b : Clock) : Prop := a.age ≤ b.age ∧ b.tail ≤ a.tail

def liveTest (g : Nat) (s : Clock) : Bool :=
  ((s.age == 0 && s.tail == 2) || (s.tail < s.age && s.tail ≤ 2)) && (s.age+3 ≤ g+s.tail)

theorem liveTest_iff (g : Nat) (s : Clock) : liveTest g s = true ↔ live g s := by
  cases s
  simp [liveTest,live,plausible,reset]

def slot (s : Clock) : Nat := 3*s.age+s.tail

def readSlot (k : Nat) : Clock := ⟨k/3,k%3⟩

theorem read_back {g : Nat} {s : Clock} (h : live g s) : readSlot (slot s) = s := by
  rcases s with ⟨a,t⟩
  simp [readSlot,slot,live,plausible,reset] at *
  omega

theorem slot_limit {g : Nat} {s : Clock} (h : live g s) : slot s < 3*g := by
  rcases s with ⟨a,t⟩
  simp [slot,live,plausible,reset] at *
  omega

def checkAll (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && checkAll f n

theorem checkAll_spec {n : Nat} {f : Nat → Bool} (h : checkAll f n = true)
    {i : Nat} (v : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with rfl|u
    · exact h.1
    · exact ih h.2 u

end Eighteen
