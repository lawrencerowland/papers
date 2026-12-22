import LastStep

/- Strict changes of the worst minimum at the first two layers.
   Write n as (n-1)+1 throughout. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

theorem oneFree (m e h : Nat) (w : 1 ≤ h) :
    allowance m e h 1 = max (min e (2^m-1)+3) (min (e+h) (2^m)+1) :=
  if_neg (Nat.ne_of_gt w)

theorem earlyCap (m e h : Nat) (z : h ≤ 2^m) :
    allowance m e h 2 = min e (2^m-1) + h + 2 := by
  rw [twoFormula,if_pos z,ceiling,quota,patterns,
      Nat.min_eq_left (Nat.add_le_add_left z (2^m-1)),Nat.add_min_add_right]

theorem firstLayer (m e h : Nat) :
    allowance m e h 0 < allowance m e h 1 ↔ 1 ≤ h ∨ (1 < 2^m ∧ 1 ≤ e) := by
  change 2 < _ ↔ _
  rcases Nat.eq_or_lt_of_le (Nat.zero_le h) with H | H
  · subst h
    have f : allowance m e 0 1 = min e (2^m-1)+2 := rfl
    rw [f]
    have j : 1 < (2:Nat)^m ↔ 1 ≤ (2:Nat)^m-1 :=
      ⟨fun t => Nat.le_of_succ_le_succ (Nat.le_trans t (Nat.le_of_eq (patterns m).symm)),
        fun t => Nat.le_trans (Nat.succ_le_succ t) (Nat.le_of_eq (patterns m))⟩
    constructor
    · intro z
      obtain ⟨a,b⟩ := Nat.le_min.mp
        (Nat.le_of_add_le_add_right (show 1+2 ≤ min e (2^m-1)+2 from z))
      exact .inr ⟨j.mpr b,a⟩
    · rintro (z|⟨b,a⟩)
      · exact (Nat.not_succ_le_zero _ z).elim
      · exact Nat.add_le_add_right (Nat.le_min.mpr ⟨a,j.mp b⟩) 2
  · rw [oneFree m e h H]
    have k := Nat.le_trans (Nat.le_add_left 3 (min e (2^m-1)))
      (Nat.le_max_left _ (min (e+h) (2^m)+1))
    exact ⟨fun _ => .inl H,fun _ => k⟩

theorem singleEss (m e : Nat) :
    allowance m e 1 1 = allowance m e 1 2 := by
  have v : 1 ≤ (2:Nat)^m := Nat.pow_pos (Nat.succ_pos 1)
  have f : min (e+1) (2^m) = min e (2^m-1)+1 := by
    rw [← Nat.add_min_add_right,patterns]
  rw [oneFree _ _ _ (Nat.le_refl _),earlyCap _ _ _ v,f,Nat.max_eq_left (Nat.le_succ _)]

theorem lonePattern (m e h : Nat) (n : 2^m ≤ 1) (y : 1 ≤ h) :
    allowance m e h 1 = allowance m e h 2 := by
  have p := Nat.le_antisymm n (show 1 ≤ 2^m from Nat.pow_pos (Nat.succ_pos 1))
  rcases Nat.eq_or_lt_of_le y with v|v
  · subst h; exact singleEss m e
  have x : 2 ≤ e+h := Nat.le_trans v (Nat.le_add_left h e)
  rw [oneFree _ _ _ y,twoFormula,p,if_neg (Nat.not_le_of_lt v),
      Nat.min_eq_right (Nat.le_trans y (Nat.le_add_left h e)),
      Nat.min_eq_right (Nat.zero_le e),Nat.min_eq_right (Nat.succ_le_succ x)]
  rfl

theorem lateStep (m e h : Nat) (n : 1 < 2^m) (z : 2^m < h) :
    allowance m e h 1 < allowance m e h 2 := by
  have y := Nat.lt_trans n z
  rw [oneFree m e h (Nat.le_of_lt y),twoFormula,if_neg (Nat.not_le_of_lt z)]
  let a := min e (2^m-1)
  have b : a + 1 ≤ 2^m := Nat.le_trans
    (Nat.succ_le_succ (Nat.min_le_right _ _)) (Nat.le_of_eq (patterns m))
  have v : a+3 ≤ e+h := Nat.add_le_add (Nat.min_le_left _ _) (Nat.lt_of_le_of_lt n z)
  have w : (a+1)+2 ≤ 2^m+2^m := Nat.add_le_add b n
  have c : min (e+h) (2^m) + 1 ≤ 2^m+1 := Nat.succ_le_succ (Nat.min_le_right _ _)
  apply Nat.le_min.mpr
  constructor
  · apply Nat.succ_le_succ
    exact Nat.max_le.mpr ⟨v,Nat.le_trans c (Nat.le_trans z (Nat.le_add_left h e))⟩
  · apply Nat.succ_le_succ
    exact Nat.max_le.mpr ⟨w,Nat.le_trans c (Nat.add_le_add_left (Nat.le_of_lt n) _)⟩


theorem earlyStep (m e h : Nat) (y : 2 ≤ h) (z : h ≤ 2^m) :
    allowance m e h 1 < allowance m e h 2 := by
  rw [oneFree m e h (Nat.le_of_succ_le y),earlyCap m e h z]
  have w : min (e+h) (2^m) ≤ min e (2^m-1)+h := by
    rw [← Nat.add_min_add_right]
    apply Nat.le_min.mpr
    refine ⟨Nat.min_le_left _ _,Nat.le_trans (Nat.min_le_right _ _) ?_⟩
    exact Nat.le_trans (Nat.le_of_eq (patterns m).symm)
      (Nat.add_le_add_left (Nat.le_of_succ_le y) _)
  apply Nat.succ_le_succ
  apply Nat.max_le.mpr
  exact ⟨Nat.succ_le_succ (Nat.add_le_add_left y _),Nat.succ_le_succ w⟩

theorem secondLayer (m e h : Nat) :
    allowance m e h 1 < allowance m e h 2 ↔ 1 < 2^m ∧ 2 ≤ h := by
  constructor
  · intro f
    have y : 1 ≤ h := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le h) with v|v
      · subst h
        rw [earlyCap m e 0 (Nat.zero_le _)] at f
        exact (Nat.lt_irrefl _ f).elim
      · exact v
    constructor
    · exact Nat.lt_of_not_ge (fun n => Nat.ne_of_lt f (lonePattern m e h n y))
    · rcases Nat.eq_or_lt_of_le y with v|v
      · subst h
        exact (Nat.ne_of_lt f (singleEss m e)).elim
      · exact v
  · rintro ⟨n,y⟩
    rcases Nat.lt_or_ge (2^m) h with z|z
    · exact lateStep m e h n z
    · exact earlyStep m e h y z

theorem largeJump (m : Nat) (n : 1 < 2^m) :
    allowance m 0 (2^m+2^m) 1 = 2^m+1 ∧
    allowance m 0 (2^m+2^m) 2 = 2^m+2^m+1 := by
  have u := Nat.le_of_lt n
  have w : 2^m < (2:Nat)^m+2^m := Nat.add_le_add_left u (2^m)
  have j := Nat.le_trans u (Nat.le_add_right (2^m) (2^m))
  rw [oneFree _ _ _ j,twoFormula,if_neg (Nat.not_le_of_lt w),
      Nat.zero_add,Nat.min_eq_left (Nat.zero_le _),Nat.min_eq_right (Nat.le_add_right _ _),
      Nat.max_eq_right (Nat.succ_le_succ n),Nat.min_eq_left (Nat.le_refl _)]
  exact ⟨rfl,rfl⟩


theorem jumpLimit (m e h : Nat) :
    allowance m e h 2 ≤ allowance m e h 1 + 2^m := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le h) with y|y
  · subst h
    rw [earlyCap m e 0 (Nat.zero_le _)]
    exact Nat.le_add_right _ _
  rw [oneFree _ _ _ y]
  rcases Nat.lt_or_ge (2^m) h with z|z
  · rw [twoFormula,if_neg (Nat.not_le_of_lt z),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_lt z) (Nat.le_add_left h e))]
    apply Nat.le_trans (Nat.min_le_right _ _)
    rw [Nat.add_right_comm (2^m) (2^m) 1]
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _
  · rw [earlyCap _ _ _ z,Nat.add_right_comm _ h 2]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _)) z

end Cell

#print axioms Cell.oneFree
#print axioms Cell.earlyCap
#print axioms Cell.firstLayer
#print axioms Cell.singleEss
#print axioms Cell.lonePattern
#print axioms Cell.lateStep
#print axioms Cell.earlyStep
#print axioms Cell.secondLayer
#print axioms Cell.largeJump
#print axioms Cell.jumpLimit
