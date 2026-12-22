import Starts

/- Put the ordinary existential calls first. At depth two, any repeat
   sought through another person must fit one of those calls. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

theorem fromStart (em : EM) {a r : Nat} (n : a ≤ 2^m-1) (b : r ≤ a+1)
    (f : a-e+r ≤ h) (x : depth (requireAll m e r a) ≤ k) :
    attains m e h k (a+r+2) := by
  have t : a < 2^m := by
    have p := Nat.succ_le_succ n
    exact Nat.le_trans p (Nat.le_of_eq (patterns m))
  have d := exactRequest em e r a t
  rw [amount,Nat.min_eq_right b] at d
  have z := accounts m e r a
  refine ⟨_,⟨⟨z.1,?_,?_⟩,x⟩,⟨_,d.1⟩,d.2⟩
  · rw [ordinary]; exact Nat.min_le_right _ _
  · rw [z.2.2,Nat.min_eq_right b]; exact f

theorem soloStart (em : EM) (m e h : Nat) {r : Nat} (w : r ≤ 1) (y : r ≤ h) :
    attains m e h 1 (min e (2^m-1) + r + 2) := by
  have b := Nat.min_le_left e (2^m-1)
  apply fromStart em (Nat.min_le_right _ _)
    (Nat.le_trans w (Nat.succ_le_succ (Nat.zero_le _))) _
    ((requestDepth _ _ _ _).2.2 w b)
  rw [Nat.sub_eq_zero_of_le b,Nat.zero_add]
  exact y

theorem earlyAllocation (k e h c : Nat) (x : c ≤ e+h)
    (y : c ≤ k+h) (z : c ≤ k+(k+1)) :
    ∃ a r, a ≤ k ∧ r ≤ a+1 ∧ a+r = c ∧ a-e+r ≤ h ∧ (h ≤ k+1 → r ≤ e+1) := by
  rcases Nat.le_total c k with d | d
  · refine ⟨c,0,d,Nat.zero_le _,Nat.add_zero _,?_,fun _ => Nat.zero_le _⟩
    rw [Nat.add_zero,Nat.sub_le_iff_le_add,Nat.add_comm]
    exact x
  · have f : c-k ≤ k+1 := Nat.sub_le_iff_le_add.mpr
      (by rw [Nat.add_comm]; exact z)
    have g : c-k + k = c := Nat.sub_add_cancel d
    refine ⟨k,c-k,Nat.le_refl _,f,(Nat.add_comm _ _).trans g,?_,?_⟩
    · rcases Nat.le_total k e with t | t
      · rw [Nat.sub_eq_zero_of_le t,Nat.zero_add,Nat.sub_le_iff_le_add,Nat.add_comm]
        exact y
      · rw [Nat.add_comm,← Nat.add_sub_assoc t,g,Nat.sub_le_iff_le_add,Nat.add_comm]
        exact x
    · intro p
      rw [Nat.sub_le_iff_le_add,Nat.add_right_comm e 1 k,Nat.add_assoc]
      exact Nat.le_trans x (Nat.add_le_add_left p e)

theorem ordinaryLower (em : EM) (m e h k : Nat)
    (p : 3 ≤ k ∨ (2 ≤ k ∧ h ≤ 2^m)) : attains m e h k (ceiling m e h) := by
  let t := 2^m-1
  have z := Nat.min_le_right (e+h) (min (t+h) (t+(t+1)))
  obtain ⟨x,y⟩ := Nat.le_min.mp z
  obtain ⟨a,r,b,f,g,c,w⟩ := earlyAllocation t e h (quota t e h) (Nat.min_le_left _ _) x y
  change attains m e h k (quota t e h+2)
  rw [← g]
  apply fromStart em b f c
  have d := requestDepth m e r a
  rcases p with j|⟨j,u⟩
  · exact Nat.le_trans d.1 j
  · have v : h ≤ t+1 := Nat.le_trans u (Nat.le_of_eq (patterns m).symm)
    exact Nat.le_trans (d.2.1 (w v)) j

end Cell

#print axioms Cell.fromStart
#print axioms Cell.soloStart
#print axioms Cell.earlyAllocation
#print axioms Cell.ordinaryLower
