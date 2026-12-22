import Sharp
import Linear

/- In a legal table with a bearer, a fresh demand for a distinct
   nonbearer has two presentations of equal cost. The second asks
   whether a disjunction is an essence of the bearer. -/
namespace Cell
open Plan Preimage
variable {m : Nat} {r : Table (Sign m)} {t : Sign m}

def misses : Nat → Phrase
  | 0 => .oppositeOf .bearer
  | n+1 => .both (misses n) (.oppositeOf (.atom n))
def colour (n : Nat) := Phrase.both (misses n) (.atom n)
def either (d f : Phrase) := Phrase.oppositeOf (.both (.oppositeOf d) (.oppositeOf f))
def ask (asEss : Bool) (n : Nat) :=
  if asEss then Phrase.positive (.oppositeOf (.essence (either .bearer (colour n))))
  else Phrase.existsNow (colour n)

theorem missesCost (n : Nat) : cost (misses n) = 0 := by
  induction n with
  | zero => rfl
  | succ _ h => rw [misses,cost,h]; rfl

theorem eachOne (b : Bool) (n : Nat) : cost (ask b n) = 1 := by
  have z : cost (colour n) = 0 := (missesCost n)
  cases b
  · change cost (colour n) + 1 = 1
    rw [z]
  · change (0 + cost (colour n)) + 1 = 1
    rw [z]

theorem missesAt (r : Table (Sign m)) (t : Sign m) (n : Nat) :
    eval r (misses n) t ↔ ¬r.winner t ∧ ∀ i, i < n → ¬r.tick i t := by
  induction n with
  | zero =>
    exact ⟨fun v => ⟨v,fun _ h => (Nat.not_lt_zero _ h).elim⟩,fun g => g.1⟩
  | succ n h =>
    change (eval r (misses n) t ∧ ¬r.tick n t) ↔ _
    rw [h]
    constructor
    · rintro ⟨⟨u,b⟩,f⟩
      refine ⟨u,?_⟩
      intro i q
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with rfl | a
      · exact f
      · exact b _ a
    · rintro ⟨u,b⟩
      exact ⟨⟨u,fun i a => b i (Nat.lt_succ_of_lt a)⟩,b n (Nat.lt_succ_self _)⟩

theorem other (em : EM) (l : Legal r) (z : r.chosen.wins) (b : Bool)
    (t : Sign m) (n : Nat) :
    eval r (ask b n) t ↔ ∃ s, r.present s ∧ eval r (colour n) s := by
  cases b with
  | false => exact Iff.rfl
  | true =>
    have h : r.winner r.chosen := l.winOK.symm ▸ z
    let d := either .bearer (colour n)
    have a : eval r d r.chosen := fun p => p.1 h
    change (¬ (eval r d r.chosen ∧ ¬r.more r.chosen ∧
       ∀ v, r.present v → eval r d v → v = r.chosen)) ↔ _
    constructor
    · intro u
      apply em.dne
      intro f
      apply u
      refine ⟨a,(l.only _ l.chosen z).2,?_⟩
      intro v p g
      have y : r.winner v := em.dne (fun k => g ⟨k,fun c => f ⟨v,p,c⟩⟩)
      exact (l.only v p (l.winOK ▸ y)).1
    · rintro ⟨v,p,c⟩ u
      have q := u.2.2 v p (fun k => k.2 c)
      exact ((missesAt r v n).mp c.1).1 (q.symm ▸ h)

def seek (tests : Nat → Bool) : Nat → Phrase
  | 0 => .positive .bearer
  | n+1 => .both (seek tests n) (ask (tests n) n)
def force (tests : Nat → Bool) (n : Nat) := Phrase.both (seek tests n) (misses n)

theorem seekCost (b : Nat → Bool) (n : Nat) : cost (seek b n) = n := by
  induction n with
  | zero => rfl
  | succ _ h => rw [seek,cost,eachOne,h]

theorem forceCost (b : Nat → Bool) (n : Nat) : cost (force b n) = n := by
  rw [force,cost,seekCost,missesCost,Nat.add_zero]

theorem missedUses (n : Nat) (a : n ≤ m) : uses m (misses n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨ih (Nat.le_of_succ_le a),a⟩

theorem seekUses (b : Nat → Bool) (n : Nat) (a : n ≤ m) : uses m (seek b n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    have d : uses m (colour n) := ⟨missedUses n (Nat.le_of_succ_le a),a⟩
    refine ⟨ih (Nat.le_of_succ_le a),?_⟩
    unfold ask
    cases b n
    · exact d
    · exact ⟨True.intro,d⟩

theorem allSeek (em : EM) (l : Legal r) (b : Nat → Bool) (n : Nat) (t : Sign m) :
    eval r (seek b n) t ↔ r.chosen.wins ∧
       ∀ i, i < n → ∃ v, r.present v ∧ eval r (colour i) v := by
  induction n with
  | zero =>
    change r.winner r.chosen ↔ _
    rw [l.winOK]
    exact ⟨fun w => ⟨w,fun _ g => (Nat.not_lt_zero _ g).elim⟩,fun h => h.1⟩
  | succ n ih =>
    change (eval r (seek b n) t ∧ eval r (ask (b n) n) t) ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨h,u⟩,f⟩
      refine ⟨h,?_⟩
      intro i a
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with g | g
      · subst i
        exact (other em l h _ _ n).mp f
      · exact u i g
    · rintro ⟨z,h⟩
      exact ⟨⟨z,fun i v => h _ (Nat.lt_succ_of_lt v)⟩,
        (other em l z _ _ _).mpr (h n (Nat.lt_succ_self _))⟩

def onlyMark (m k : Nat) : Sign m := ⟨fun i => i.val = k,False⟩

theorem earlier (m k : Nat) : eval (packed m) (misses k) (onlyMark m k) := by
  apply (missesAt _ _ _).mpr
  refine ⟨id,?_⟩
  rintro j h ⟨i,e,p⟩
  exact Nat.ne_of_lt h (e.symm.trans p)

theorem forceHolds (em : EM) (b : Nat → Bool) (m : Nat) :
    short (2^(m+1)+1) (force b m) := by
  have l := legalPacked m
  have a : uses m (force b m) := ⟨seekUses b m (Nat.le_refl _),missedUses m (Nat.le_refl _)⟩
  apply smallOfPoint em a
  refine ⟨packed m,onlyMark m m,l,True.intro,.inr id,?_,earlier m m⟩
  apply (allSeek em l _ _ _).mpr
  exact ⟨True.intro,fun i k => ⟨onlyMark m i,.inr id,earlier m i,⟨⟨i,k⟩,rfl,rfl⟩⟩⟩

end Cell

#print axioms Cell.misses
#print axioms Cell.colour
#print axioms Cell.either
#print axioms Cell.ask
#print axioms Cell.missesCost
#print axioms Cell.eachOne
#print axioms Cell.missesAt
#print axioms Cell.other
#print axioms Cell.seek
#print axioms Cell.force
#print axioms Cell.seekCost
#print axioms Cell.forceCost
#print axioms Cell.missedUses
#print axioms Cell.seekUses
#print axioms Cell.allSeek
#print axioms Cell.onlyMark
#print axioms Cell.earlier
#print axioms Cell.forceHolds
