import DepthUpper

namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

def attains (m e h k N : Nat) :=
  ∃ q, fits m e h k q ∧ (∃ n, short n q) ∧ ∀ n, short n q → N ≤ n

theorem zeroLower (em : EM) (m e h : Nat) : attains m e h 0 2 := by
  let d := Phrase.oppositeOf .bearer
  have a : uses m d := True.intro
  have w : pointTest m d := ⟨packed m,shade m 0,legalPacked m,True.intro,.inr id,id⟩
  refine ⟨d,⟨⟨a,Nat.zero_le _,Nat.zero_le _⟩,Nat.le_refl 0⟩,
    (smallTest em a).mpr w,?_⟩
  rintro N ⟨D,I,A,P,V,i,x,l,_,f,p,v,c,n⟩
  obtain ⟨u,b⟩ := acceptsHere f.2.1 i
  let Z := fun j y => V j y i
  let R := chart m (A i) (record P i) Z
  have g : R.chosen.wins := finitePicked em u l (u.up b c) m Z
  have d0 : ¬(code m (record P i) Z x).wins := (codeTruth em f V d a i x p).mp v
  obtain ⟨y,t,j⟩ := (legalChart em u b m Z).chosen
  apply Nat.le_trans _ n
  apply twoSeats (c x p) (c y t)
  intro e
  subst y
  exact d0 (Eq.mpr (congrArg Sign.wins j) g)

theorem paintDepth (m i k : Nat) : depth (paint m i k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [paint,depth,ih]
    unfold bitTest
    cases bits m i k <;> rfl

theorem needDepth (m r i : Nat) : depth (need m r i) = extraCost r i := by
  unfold need extraCost
  rcases Nat.lt_or_ge i r with h|h
  · rw [if_pos h,if_pos h,depth,depth,depth,paintDepth]
    rfl
  · rw [if_neg (Nat.not_lt_of_ge h),if_neg (Nat.not_lt_of_ge h),paintDepth]

theorem oneStep (r i : Nat) : extraCost r i ≤ 1 := by
  unfold extraCost
  rcases Nat.lt_or_ge i r with d|d
  · rw [if_pos d]; exact Nat.le_refl _
  · rw [if_neg (Nat.not_lt_of_ge d)]; exact Nat.zero_le _

theorem disjDepth (d : Phrase) : depth (either .bearer d) = depth d := by
  change max 0 (depth d) = depth d
  exact Nat.max_eq_right (Nat.zero_le _)

theorem callDepth (p i : Nat) (d : Phrase) :
    depth (call p i d) = depth d + 1 + (if i < p then 0 else 1) := by
  unfold call
  rcases Nat.lt_or_ge i p with h|h
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg (Nat.not_lt_of_ge h),if_neg (Nat.not_lt_of_ge h),depth,depth,depth,disjDepth]

theorem requestDepth (m p r a : Nat) :
    depth (requireAll m p r a) ≤ 3 ∧
    (r ≤ p+1 → depth (requireAll m p r a) ≤ 2) ∧
    (r ≤ 1 → a ≤ p → depth (requireAll m p r a) ≤ 1) := by
  induction a with
  | zero =>
    rw [requireAll,depth,depth,depth,needDepth,Nat.max_eq_left (oneStep r 0)]
    exact ⟨by decide,fun _ => by decide,fun _ _ => Nat.le_refl _⟩
  | succ i ih =>
    rw [requireAll,depth,callDepth,needDepth]
    have t := Nat.succ_le_succ (oneStep r (i+1))
    rcases Nat.lt_or_ge i p with h|h
    · rw [if_pos h]
      refine ⟨Nat.max_le.mpr ⟨ih.1,Nat.le_succ_of_le t⟩,
        fun b => Nat.max_le.mpr ⟨ih.2.1 b,t⟩,?_⟩
      intro b z
      have w := Nat.le_trans b (Nat.succ_le_succ (Nat.zero_le i))
      rw [extraCost,if_neg (Nat.not_lt_of_ge w)]
      exact Nat.max_le.mpr ⟨ih.2.2 b (Nat.le_of_succ_le z),Nat.le_refl _⟩
    · rw [if_neg (Nat.not_lt_of_ge h)]
      refine ⟨Nat.max_le.mpr ⟨ih.1,Nat.succ_le_succ t⟩,?_,
        fun _ z => (Nat.not_lt_of_ge h z).elim⟩
      intro b
      have w := Nat.le_trans b (Nat.succ_le_succ h)
      rw [extraCost,if_neg (Nat.not_lt_of_ge w)]
      exact Nat.max_le.mpr ⟨ih.2.1 b,Nat.le_refl _⟩

end Cell

#print axioms Cell.attains
#print axioms Cell.zeroLower
#print axioms Cell.paintDepth
#print axioms Cell.needDepth
#print axioms Cell.oneStep
#print axioms Cell.disjDepth
#print axioms Cell.callDepth
#print axioms Cell.requestDepth
