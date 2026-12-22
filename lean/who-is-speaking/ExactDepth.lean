import BearerCount

/- The least population bound at fixed depth and fixed operator counts.
   The lower bound includes an actual formula attaining the maximum. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

theorem oneLower (em : EM) (m e h : Nat) : attains m e h 1 (allowance m e h 1) := by
  change attains m e h 1 (if h = 0 then min e (2^m-1) + 2
    else max (min e (2^m-1) + 3) (min (e+h) (2^m) + 1))
  rcases Nat.eq_or_lt_of_le (Nat.zero_le h) with z|z
  · rw [if_pos z.symm]
    exact soloStart em m e h (r:=0) (Nat.zero_le _) (Nat.zero_le _)
  rw [if_neg (Nat.ne_of_gt z)]
  rcases Nat.le_total (min e (2^m-1)+3) (min (e+h) (2^m)+1) with t|t
  · rw [Nat.max_eq_right t]
    exact singleCalls em _ _ _
  · rw [Nat.max_eq_left t]
    exact soloStart em m e h (Nat.le_refl _) z

theorem twoLower (em : EM) (m e h : Nat) : attains m e h 2 (allowance m e h 2) := by
  change attains m e h 2 (if h ≤ 2^m then ceiling m e h else min (e+h) (2^m+2^m) + 1)
  rcases Nat.lt_or_ge (2^m) h with z|z
  · rw [if_neg (Nat.not_le_of_lt z)]
    exact doubleCalls em m e h z
  · rw [if_pos z]
    exact ordinaryLower em _ _ _ _ (.inr ⟨Nat.le_refl _,z⟩)

theorem depthLower (em : EM) (m e h k : Nat) : attains m e h k (allowance m e h k) := by
  match k with
  | 0 => exact zeroLower em _ _ _
  | 1 => exact oneLower em _ _ _
  | 2 => exact twoLower em _ _ _
  | i+3 => exact ordinaryLower em _ _ _ (i+3) (.inl (Nat.le_add_left 3 i))

theorem depthBound (em : EM) (m e h k : Nat) :
    (∀ q, fits m e h k q → (∃ n, short n q) → short (allowance m e h k) q) ∧
    (∃ q, fits m e h k q ∧ short (allowance m e h k) q ∧
       ∀ n, short n q → allowance m e h k ≤ n) := by
  obtain ⟨q,a,z,f⟩ := depthLower em m e h k
  exact ⟨fun _ => depthUpper em, q,a,depthUpper em a z,f⟩

theorem allBudgets (em : EM) (m e h k N : Nat) :
    (∀ q, fits m e h k q → (∃ n, short n q) → short N q) ↔ allowance m e h k ≤ N := by
  obtain ⟨j,q,a,z,f⟩ := depthBound em m e h k
  exact ⟨fun w => f N (w q a ⟨_,z⟩),fun p d b y => relax (j d b y) p⟩

end Cell

#print axioms Cell.oneLower
#print axioms Cell.twoLower
#print axioms Cell.depthLower
#print axioms Cell.depthBound
#print axioms Cell.allBudgets
