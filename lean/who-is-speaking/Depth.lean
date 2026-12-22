import ExactRecord

/- Count nesting of the four operations on clauses. G and NE
   are constants. Boolean connectives have no depth cost. -/
namespace Cell
open Plan Preimage

variable {m i : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

def depth : Phrase → Nat
  | .yes | .atom _ | .bearer | .necessary => 0
  | .oppositeOf q => depth q
  | .both q p => max (depth q) (depth p)
  | .can q | .positive q | .existsNow q | .essence q => depth q + 1

def withinDepth (m k : Nat) (d : Phrase) := uses m d ∧ depth d ≤ k

theorem paired {p q : Phrase} {k : Nat} (a : withinDepth m k p) (b : withinDepth m k q) :
    withinDepth m k (.both p q) := ⟨⟨a.1,b.1⟩,Nat.max_le.mpr ⟨a.2,b.2⟩⟩

theorem levelLiteral (em : EM) (p : Prop) (q : Phrase) (a : withinDepth m 0 q) :
    ∃ d, withinDepth m 0 d ∧ ∀ (r : Table (Sign m)) (t : Sign m), eval r d t ↔ (eval r q t ↔ p) := by
  rcases em p with h | h
  · exact ⟨q,a,fun _ _ => ⟨fun g => ⟨fun _ => h,fun _ => g⟩,fun k => k.mpr h⟩⟩
  · exact ⟨.oppositeOf q,a,fun _ _ => ⟨fun g =>
      ⟨fun k => (g k).elim,fun k => (h k).elim⟩,fun k t => h (k.mp t)⟩⟩

theorem flatWord (em : EM) (s : Sign m) (k : Nat) (b : k ≤ m) :
    ∃ d, withinDepth m 0 d ∧ ∀ (r : Table (Sign m)), Legal r →
        ∀ t, eval r d t ↔ agreesTo k t s := by
  induction k with
  | zero =>
    exact ⟨.yes,⟨True.intro,Nat.le_refl 0⟩,fun _ _ _ =>
      ⟨fun _ i e => (Nat.not_lt_zero i.val e).elim,fun _ => True.intro⟩⟩
  | succ n ih =>
    obtain ⟨d,a,h⟩ := ih (Nat.le_of_succ_le b)
    let j : Fin m := ⟨n,b⟩
    obtain ⟨e,c,z⟩ := levelLiteral em (s.marks j) (.atom n) (m:=m) ⟨b,Nat.le_refl 0⟩
    refine ⟨.both d e,paired a c,?_⟩
    intro r l t
    have u : eval r (.atom n) t ↔ t.marks j := by
      change r.tick _ _ ↔ _
      rw [l.lightOK]
      exact lightBit t j
    change (eval r d t ∧ eval r e t) ↔ _
    rw [h r l t,z r t,u]
    constructor
    · rintro ⟨old,fresh⟩ i q
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with g | g
      · have e : i = j := Fin.eq_of_val_eq g
        exact e.symm ▸ fresh
      · exact old i g
    · intro all
      exact ⟨fun i l1 => all i (Nat.lt_succ_of_lt l1),all j (Nat.lt_succ_self n)⟩

theorem flatName (em : EM) (s : Sign m) : ∃ d, names s d ∧ depth d ≤ 0 := by
  obtain ⟨d,a,h⟩ := flatWord em s m (Nat.le_refl _)
  obtain ⟨e,b,g⟩ := levelLiteral em s.wins .bearer (m:=m) ⟨True.intro,Nat.le_refl 0⟩
  refine ⟨.both d e,⟨(paired a b).1,?_⟩,(paired a b).2⟩
  intro r l t
  change (eval r d t ∧ eval r e t) ↔ _
  rw [h r l t,g r t]
  change (agreesTo m t s ∧ (r.winner t ↔ s.wins)) ↔ _
  rw [l.winOK]
  constructor
  · rintro ⟨v,w⟩
    exact sameSign (fun i => v i i.isLt) w
  · rintro rfl
    exact ⟨fun _ _ => Iff.rfl,Iff.rfl⟩


def atMost (k : Nat) (r u : Table (Sign m)) (s t : Sign m) :=
  ∀ d, withinDepth m k d → (eval r d s ↔ eval u d t)

theorem flatMatch (l : Legal r) (k : Legal u) (s : Sign m) :
    atMost 0 r u s s := by
  intro d b
  have a := b.2
  clear b
  induction d with
  | yes | necessary => exact Iff.rfl
  | bearer =>
    change r.winner s ↔ u.winner s
    rw [l.winOK,k.winOK]
  | atom j =>
    change r.tick j s ↔ u.tick j s
    rw [l.lightOK,k.lightOK]
  | oppositeOf _ h => exact not_congr (h a)
  | both _ _ p q =>
    have z := Nat.max_le.mp a
    exact and_congr (p z.1) (q z.2)
  | can _ _ | positive _ _ | existsNow _ _ | essence _ _ =>
    exact (Nat.not_succ_le_zero _ a).elim

theorem flatIff (em : EM) (l : Legal r) (k : Legal u) :
    atMost 0 r u s t ↔ s = t := by
  constructor
  · intro a
    obtain ⟨d,h,b⟩ := flatName em t
    exact (h.2 r l s).mp ((a d ⟨h.1,b⟩).mpr ((h.2 u k t).mpr rfl))
  · rintro rfl
    exact flatMatch l k _

end Cell

#print axioms Cell.depth
#print axioms Cell.withinDepth
#print axioms Cell.paired
#print axioms Cell.levelLiteral
#print axioms Cell.flatWord
#print axioms Cell.flatName
#print axioms Cell.atMost
#print axioms Cell.flatMatch
#print axioms Cell.flatIff
