import Palette

namespace Cell
open Plan Preimage

/- Type zero is the current person. For i < r require a second
   member of type i. Seek type i+1 using an ordinary existential
   when i < p, otherwise use the bearer's essence. -/
def extraCost (r i : Nat) := if i < r then 1 else 0
def need (m r i : Nat) :=
  let d := paint m i m
  if i < r then Phrase.both d (.oppositeOf (.essence d)) else d
def call (p i : Nat) (d : Phrase) :=
  if i < p then Phrase.existsNow d
  else Phrase.positive (.oppositeOf (.essence (either .bearer d)))
def requireAll (m p r : Nat) : Nat → Phrase
  | 0 => .both (.positive .bearer) (need m r 0)
  | i+1 => .both (requireAll m p r i) (call p i (need m r (i+1)))

variable {m : Nat} {u : Table (Sign m)}

theorem needPrice (m r i : Nat) : uses m (need m r i) ∧
    cost (need m r i) = extraCost r i ∧ essCost (need m r i) = extraCost r i := by
  obtain ⟨a,f,g⟩ := paintPlain i m (Nat.le_refl _)
  rcases Nat.lt_or_ge i r with h|h
  · have t : need m r i = .both (paint m i m) (.oppositeOf (.essence (paint m i m))) :=
      if_pos h
    rw [t,extraCost,if_pos h]
    refine ⟨⟨a,a⟩,?_,?_⟩
    · rw [cost,cost,cost,f]
    · rw [essCost,essCost,essCost,g]
  · have t : need m r i = paint m i m := if_neg (Nat.not_lt_of_ge h)
    rw [t,extraCost,if_neg (Nat.not_lt_of_ge h)]
    exact ⟨a,f,g⟩

theorem which (em : EM) (l : Legal u) (r i : Nat) (s : Sign m) (_w : u.present s) :
    eval u (need m r i) s ↔ s = shade m i ∧ (i < r → u.more s) := by
  have e := paintName m i
  rcases Nat.lt_or_ge i r with h|h
  · have t : need m r i = .both (paint m i m) (.oppositeOf (.essence (paint m i m))) :=
      if_pos h
    rw [t]
    constructor
    · rintro ⟨a,f⟩
      have g := (e.2 _ l s).mp a
      exact ⟨g,fun _ => em.dne (fun n =>
        f ⟨a,n,fun z _ v => ((e.2 _ l z).mp v).trans g.symm⟩)⟩
    · rintro ⟨a,f⟩
      exact ⟨(e.2 _ l s).mpr a,fun v => v.2.1 (f h)⟩
  · have t : need m r i = paint m i m := if_neg (Nat.not_lt_of_ge h)
    rw [t,e.2 _ l s]
    exact ⟨fun a => ⟨a,fun v => (Nat.not_lt_of_ge h v).elim⟩,fun f => f.1⟩

def wanted (u : Table (Sign m)) (r i : Nat) :=
  u.present (shade m i) ∧ (i < r → u.more (shade m i))

theorem askNeeded (em : EM) (l : Legal u) (z : u.chosen.wins) (p j r i : Nat)
    (t : Sign m) : eval u (call p j (need m r i)) t ↔ wanted u r i := by
  have v : (∃ s, u.present s ∧ eval u (need m r i) s) ↔ wanted u r i := by
    constructor
    · rintro ⟨s,a,b⟩
      obtain ⟨rfl,d⟩ := (which em l r i s a).mp b
      exact ⟨a,d⟩
    · rintro ⟨a,b⟩
      exact ⟨_,a,(which em l _ _ _ a).mpr ⟨rfl,b⟩⟩
  unfold call
  rcases Nat.lt_or_ge j p with h|h
  · rw [if_pos h]
    exact v
  · rw [if_neg (Nat.not_lt_of_ge h)]
    have w : u.winner u.chosen := l.winOK.symm ▸ z
    let d := either .bearer (need m r i)
    have a : eval u d u.chosen := fun o => o.1 w
    change (¬(eval u d u.chosen ∧ ¬u.more u.chosen ∧
      ∀ s, u.present s → eval u d s → s = u.chosen)) ↔ _
    constructor
    · intro f
      apply v.mp
      apply em.dne
      intro n
      apply f
      refine ⟨a,(l.only _ l.chosen z).2,?_⟩
      intro s k g
      have y : u.winner s := em.dne (fun b => g ⟨b,fun c => n ⟨s,k,c⟩⟩)
      exact (l.only s k (l.winOK ▸ y)).1
    · intro f g
      obtain ⟨s,k,b⟩ := v.mpr f
      have y := g.2.2 s k (fun o => o.2 b)
      have d1 : s.wins := y.symm ▸ z
      exact (Eq.mp (congrArg Sign.wins ((which em l r i s k).mp b).1) d1 : False)

theorem listMeaning (em : EM) (l : Legal u) (p r a : Nat) (s : Sign m)
    (w : u.present s) : eval u (requireAll m p r a) s ↔
    u.chosen.wins ∧ s = shade m 0 ∧ ∀ i, i ≤ a → wanted u r i := by
  induction a with
  | zero =>
    change (u.winner u.chosen ∧ eval u (need m r 0) s) ↔ _
    rw [l.winOK,which em l _ _ _ w]
    constructor
    · rintro ⟨g,e,f⟩
      subst s
      refine ⟨g,rfl,?_⟩
      intro i b
      have h := Nat.eq_zero_of_le_zero b
      subst i
      exact ⟨w,f⟩
    · rintro ⟨g,e,f⟩
      subst s
      exact ⟨g,rfl,(f 0 (Nat.le_refl _)).2⟩
  | succ n ih =>
    change (eval u (requireAll m p r n) s ∧ eval u (call p n (need m r (n + 1))) s) ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨g,q,f⟩,v⟩
      refine ⟨g,q,?_⟩
      intro i b
      rcases Nat.eq_or_lt_of_le b with e | e
      · subst i
        exact (askNeeded em l g p n r (n+1) s).mp v
      · exact f i (Nat.le_of_lt_succ e)
    · rintro ⟨g,q,f⟩
      exact ⟨⟨g,q,fun i e => f i (Nat.le_succ_of_le e)⟩,
        (askNeeded em l g _ _ _ _ _).mpr (f _ (Nat.le_refl _))⟩

theorem callCost (p i : Nat) (d : Phrase) (a : uses m d) :
    uses m (call p i d) ∧ cost (call p i d) = cost d + 1 ∧
    essCost (call p i d) = essCost d + (if i < p then 0 else 1) := by
  unfold call
  rcases Nat.lt_or_ge i p with h|h
  · rw [if_pos h,if_pos h]
    exact ⟨a,rfl,rfl⟩
  · rw [if_neg (Nat.not_lt_of_ge h),if_neg (Nat.not_lt_of_ge h)]
    refine ⟨⟨True.intro,a⟩,?_,?_⟩
    · change (0 + cost d) + 1 = _
      rw [Nat.zero_add]
    · change (0 + essCost d) + 1 = _
      rw [Nat.zero_add]

end Cell

#print axioms Cell.extraCost
#print axioms Cell.need
#print axioms Cell.call
#print axioms Cell.requireAll
#print axioms Cell.needPrice
#print axioms Cell.which
#print axioms Cell.wanted
#print axioms Cell.askNeeded
#print axioms Cell.listMeaning
#print axioms Cell.callCost
