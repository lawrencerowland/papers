import DirectOnly

/- Spend a single existential to prohibit every remaining singleton
   in a block. The presence of each type is required separately. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b i j : Nat}

def safeBlock (m i : Nat) : Nat → Phrase
  | 0 => .yes
  | j+1 => .both (safeBlock m i j) (.oppositeOf (.essence (paint m (i+j) m)))

def noSingle (m i j : Nat) :=
  Phrase.oppositeOf (.existsNow (.oppositeOf (safeBlock m i j)))

theorem blockBill (m i j : Nat) :
    uses m (safeBlock m i j) ∧ exCost (safeBlock m i j) = 0 ∧
    essCost (safeBlock m i j) = j ∧ depth (safeBlock m i j) ≤ 1 := by
  induction j with
  | zero => exact ⟨True.intro,rfl,rfl,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨l,c,d⟩ := paintPlain (i+j) m (Nat.le_refl (m:Nat))
    rw [sumCost,d,Nat.add_zero] at c
    rw [safeBlock,exCost,exCost,exCost,c,essCost,essCost,essCost,d,depth,depth,depth,
      paintDepth,ih.2.1,ih.2.2.1]
    exact ⟨⟨ih.1,l⟩,rfl,rfl,Nat.max_le.mpr ⟨ih.2.2.2,Nat.le_refl _⟩⟩

theorem blockAt (m i j : Nat) (r : Table (Sign m)) (t : Sign m) :
    eval r (safeBlock m i j) t ↔
    ∀ x, i ≤ x → x < i+j → ¬eval r (.essence (paint m x m)) t := by
  induction j with
  | zero => exact ⟨fun _ _ a b => (Nat.not_lt_of_ge a b).elim,fun _ => True.intro⟩
  | succ j ih =>
    change (eval r (safeBlock m i j) t ∧ ¬eval r (.essence (paint m (i+j) m)) t) ↔ _
    rw [ih]
    constructor
    · rintro ⟨f,g⟩ x v b
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with e|e
      · subst x; exact g
      · exact f x v e
    · intro f
      exact ⟨fun x v b => f x v (Nat.lt_succ_of_lt b),
        f _ (Nat.le_add_right _ _) (Nat.lt_succ_self _)⟩

theorem batchReads (em : EM) (l : Legal r) (i j : Nat) (s : Sign m) :
    eval r (noSingle m i j) s ↔
    ∀ x, i ≤ x → x < i+j → r.present (shade m x) → r.more (shade m x) := by
  constructor
  · intro f x a b v
    apply em.dne
    intro w
    have h := (paintName m x).2 _ l
    apply f
    refine ⟨shade m x,v,?_⟩
    intro y
    exact (blockAt _ _ _ _ _).mp y x a b
      ⟨(h _).mpr rfl,w,fun t _ z => (h t).mp z⟩
  · rintro f ⟨t,p,w⟩
    apply w
    apply (blockAt _ _ _ _ _).mpr
    intro x a b v
    have y := ((paintName m x).2 _ l _).mp v.1
    subst t
    exact v.2.1 (f x a b p)

def pooled (m a p j : Nat) :=
  Phrase.both (requireAll m p (p+1) a) (noSingle m (p+1) j)

theorem pooledMeans (em : EM) (m a p j : Nat) (z : p+1+j ≤ a+1) :
    synonymous (pooled m a p j) (requireAll m 0 (p+1+j) a) := by
  apply agreeAll em (m:=m) (p:=pooled m a p j) ⟨(accounts _ _ _ _).1,(blockBill m (p+1) j).1⟩ (accounts m 0 (p+1+j) a).1
  intro r s l v
  change (eval r (requireAll m p (p+1) a) s ∧ eval r (noSingle m (p+1) j) s) ↔ _
  rw [listMeaning em l p _ _ s v,batchReads em l,listMeaning em l 0 _ _ s v]
  constructor
  · rintro ⟨⟨w,t,y⟩,k⟩
    refine ⟨w,t,fun i g => ⟨(y i g).1,?_⟩⟩
    intro h
    rcases Nat.lt_or_ge i (p+1) with f|f
    · exact (y i g).2 f
    · exact k i f h (y i g).1
  · rintro ⟨w,t,y⟩
    refine ⟨⟨w,t,fun i g => ⟨(y i g).1,?_⟩⟩,?_⟩
    · exact fun f => (y i g).2 (Nat.lt_of_lt_of_le f (Nat.le_add_right _ _))
    · exact fun i _ f _ => (y i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le f z))).2 f

end Cell

#print axioms Cell.safeBlock
#print axioms Cell.noSingle
#print axioms Cell.blockBill
#print axioms Cell.blockAt
#print axioms Cell.batchReads
#print axioms Cell.pooled
#print axioms Cell.pooledMeans
