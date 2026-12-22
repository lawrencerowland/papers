import Early

/- At the bearer itself the outer positivity operator can be removed.
   Thus a denial of essence can ask directly for another person. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}

def direct (p i : Nat) (d : Phrase) :=
  if i < p then Phrase.existsNow d
  else Phrase.oppositeOf (.essence (either .bearer d))

def census (m p r : Nat) : Nat → Phrase
  | 0 => .bearer
  | i+1 => .both (census m p r i) (direct p i (need m r i))

theorem directReading (p i : Nat) (d : Phrase) (r : Table (Sign m)) :
    eval r (direct p i d) r.chosen ↔ eval r (call p i d) r.chosen := by
  unfold direct call
  rcases Nat.lt_or_ge i p with w|w
  · rw [if_pos w,if_pos w]
  · rw [if_neg (Nat.not_lt_of_ge w),if_neg (Nat.not_lt_of_ge w)]; exact Iff.rfl

theorem censusReads (em : EM) (l : Legal r) (g : r.chosen.wins)
    (p u a : Nat) (b : r.present s) :
    eval r (census m p u a) s ↔ s = r.chosen ∧ ∀ i, i < a → wanted r u i := by
  induction a with
  | zero =>
    change r.winner s ↔ _
    rw [l.winOK]
    exact ⟨fun w => ⟨(l.only _ b w).1,fun i h => (Nat.not_lt_zero i h).elim⟩,
      fun w => w.1.symm ▸ g⟩
  | succ a ih =>
    change (eval r (census m p u a) s ∧ eval r (direct p a (need m u a)) s) ↔ _
    rw [ih]
    have h := (directReading p a (need m u a) r).trans (askNeeded em l g p a u a _)
    constructor
    · rintro ⟨⟨rfl,f⟩,z⟩
      refine ⟨rfl,?_⟩
      intro i t
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with e|e
      · subst i; exact h.mp z
      · exact f _ e
    · rintro ⟨rfl,f⟩
      exact ⟨⟨rfl,fun i t => f i (Nat.lt_succ_of_lt t)⟩,h.mpr (f _ (Nat.lt_succ_self _))⟩

theorem directCost (p i : Nat) (d : Phrase) (a : uses m d) :
    uses m (direct p i d) ∧ cost (direct p i d) = cost d + 1 ∧
    essCost (direct p i d) = essCost d + (if i < p then 0 else 1) ∧
    depth (direct p i d) = depth d + 1 := by
  have z := callCost p i d a
  unfold direct
  unfold call at z
  rcases Nat.lt_or_ge i p with h|h
  · rw [if_pos h] at z ⊢
    exact ⟨z.1,z.2.1,z.2.2,rfl⟩
  · rw [if_neg (Nat.not_lt_of_ge h)] at z ⊢
    refine ⟨z.1,z.2.1,z.2.2,?_⟩
    rw [depth,depth,disjDepth]

theorem censusPrice (m p r a : Nat) :
    uses m (census m p r a) ∧ cost (census m p r a) = a + min a r ∧
    essCost (census m p r a) = a-p + min a r ∧
    depth (census m p r a) ≤ 2 ∧ (r=0 → depth (census m p r a) ≤ 1) := by
  induction a with
  | zero =>
    rw [Nat.min_eq_left (Nat.zero_le r),Nat.zero_sub]
    exact ⟨True.intro,rfl,rfl,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨a,t,u⟩ := needPrice m r i
    obtain ⟨b,c,d,j⟩ := directCost p i _ a
    rw [census,cost,essCost,depth,ih.2.1,ih.2.2.1,c,d,j,t,u,needDepth,increment r i,rest]
    refine ⟨⟨ih.1,b⟩,?_,?_,Nat.max_le.mpr ⟨ih.2.2.2.1,Nat.succ_le_succ (oneStep r i)⟩,?_⟩
    · rw [Nat.add_comm (extraCost _ _) 1,Nat.add_assoc,Nat.add_left_comm (min _ _) 1,
        Nat.add_assoc]
    · rw [Nat.add_comm (extraCost _ _),Nat.add_assoc,Nat.add_left_comm (min _ _),
        Nat.add_assoc]
    · intro z
      apply Nat.max_le.mpr
      refine ⟨ih.2.2.2.2 z,?_⟩
      rw [z,extraCost,if_neg (Nat.not_lt_zero _)]
      exact Nat.le_refl _

theorem censusEx (m p r a : Nat) : exCost (census m p r a) = min a p := by
  have b := sumCost (census m p r a)
  rw [(censusPrice m p r a).2.1,(censusPrice m p r a).2.2.1,← Nat.add_assoc] at b
  have j := Nat.add_right_cancel b
  apply Nat.add_right_cancel (m:=a-p)
  rw [Nat.add_comm (min a p),Nat.sub_add_min_cancel]
  exact j.symm

end Cell

#print axioms Cell.direct
#print axioms Cell.census
#print axioms Cell.directReading
#print axioms Cell.censusReads
#print axioms Cell.directCost
#print axioms Cell.censusPrice
#print axioms Cell.censusEx
