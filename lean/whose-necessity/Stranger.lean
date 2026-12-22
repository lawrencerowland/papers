import Qualities

/- Amount of first-person information fixed when we vary strangers.
   Existence E, the current states, all elections, and any protected
   histories remain fixed. Alternatives share the same accessibility. -/
namespace Bearer
open TheoremIV
variable {D W C : Type} {q r : D → W → C} {g : C}
    {E : Property D W} {x : D} {w : W} {S : D → Prop}

structure Same (q r : D → W → C) (g : C) (x : D) (w : W) (S : D → Prop) : Prop where
  here : ∀ i, r i w = q i w
  own : ∀ v, r x v = q x v
  others : ∀ i, S i → ∀ v, r i v = q i v
  elected : ∀ i v, r i v = g ↔ q i v = g

theorem unchanged (h : Same q r g x w S) (a : Recurs q E g) : Recurs r E g := by
  intro v
  obtain ⟨i,e,b⟩ := a v
  exact ⟨i,e,(h.elected i v).mpr b⟩

theorem samePremises (h : Same q r g x w S) (a : Recurs q E g) :
    Six (Cluster q E g) (Admit q) ∧ Six (Cluster r E g) (Admit r) ∧
    (∀ i v, Elected (Cluster q E g) (Admit q) i v ↔
            Elected (Cluster r E g) (Admit r) i v) ∧
    (∀ p v, (Cluster q E g).P (Test q p) v ↔ (Cluster r E g).P (Test r p) v) ∧
    (∀ p i, Test q p i w ↔ Test r p i w) ∧
    (∀ p v, Test q p x v ↔ Test r p x v) := by
  have b := unchanged h a
  refine ⟨six _ _ _ a, six _ _ _ b,?_,?_,?_,?_⟩
  · intro i v
    rw [election,election,h.elected]
  · intro p v
    rw [vote q E g a, vote r E g b]
  · intro p i
    unfold Test
    rw [h.here]
  · intro p v
    unfold Test
    rw [h.own]

def Guaranteed (q : D → W → C) (E : Property D W) (g : C)
    (x : D) (w : W) (S : D → Prop) :=
  ∀ r, Same q r g x w S → Needs r E g x w

def Covered (q : D → W → C) (E : Property D W) (x : D) (w : W) (S : D → Prop) :=
  ∀ v, ∃ i, (i=x ∨ S i) ∧ E i v ∧ q i v = q x w

def Keeps (q : D → W → C) (E : Property D W) (x : D) (w : W) :=
  ∀ v, E x v ∧ q x v = q x w

theorem coverSuffices (t : Covered q E x w S) : Guaranteed q E g x w S := by
  intro r h
  apply (recurrence r E g x w).mpr
  intro v
  obtain ⟨i,p,e,b⟩ := t v
  have k : r i v = q i v := by
    rcases p with rfl|a
    · exact h.own v
    · exact h.others i a v
  exact ⟨i,e,k.trans (b.trans (h.here x).symm)⟩

theorem keepIff : Covered q E x w (fun _ => False) ↔ Keeps q E x w := by
  constructor
  · intro h v
    obtain ⟨i,p,k⟩ := h v
    rcases p with rfl|a
    · exact k
    · exact a.elim
  · exact fun h v => ⟨x,Or.inl rfl,h v⟩

theorem keepStable (a : Same q r g x w S) : Keeps q E x w ↔ Keeps r E x w := by
  unfold Keeps
  simp only [a.own]

theorem goldReserved (a : Recurs q E g) (b : q x w = g) : Guaranteed q E g x w S := by
  intro r h
  apply (recurrence r E g x w).mpr
  rw [h.here,b]
  exact unchanged h a

theorem justTwo (h : Same q r g x w S) (c : C) (two : ∀ i : C, i = g ∨ i = c) : q = r := by
  funext i v
  rcases two (q i v) with e|e
  · exact e.trans ((h.elected i v).mpr e).symm
  · rcases two (r i v) with t|t
    · exact ((h.elected i v).mp t).trans t.symm
    · exact e.trans t.symm

/- If another subject carries g throughout, two subjects cannot display
   the switch. This fails without a fixed separate bearer of g. -/
theorem twoWithAnchor {j : D} (h : Same q r g x w S)
    (gold : ∀ v, q j v = g) (two : ∀ i, i=x ∨ i=j) : q = r := by
  funext i v
  rcases two i with e|e
  · subst i
    exact (h.own v).symm
  · subst i
    exact (gold v).trans ((h.elected j v).mpr (gold v)).symm

variable [cut : (p : Prop) → Decidable p]

def Strip (q : D → W → C) (g : C) (x : D) (w : W) (S : D → Prop) (d : C)
    (i : D) (v : W) :=
  if v=w ∨ (i=x ∨ S i) ∨ q i v = g then q i v else d

theorem stripSame {d : C} (z : d ≠ g) :
    Same q (Strip q g x w S d) g x w S := by
  refine ⟨fun i => if_pos (Or.inl rfl),fun v => if_pos (Or.inr (Or.inl (Or.inl rfl))),
          fun i s v => if_pos (Or.inr (Or.inl (Or.inr s))),?_⟩
  intro i v
  unfold Strip
  rcases Decidable.em (v=w ∨ (i=x ∨ S i) ∨ q i v = g) with p|n
  · rw [if_pos p]
  · rw [if_neg n]
    exact ⟨fun t => (z t).elim,fun t => (n (Or.inr (Or.inr t))).elim⟩

theorem coverNecessary {d : C} (a : E x w) (b : q x w ≠ g)
    (k : d ≠ q x w) (z : d ≠ g) (u : Guaranteed q E g x w S) :
    Covered q E x w S := by
  let r := Strip q g x w S d
  have h : Same q r g x w S := stripSame z
  intro v
  obtain ⟨i,e,t⟩ := (recurrence r E g x w).mp (u r h) v
  rw [h.here] at t
  change (if v=w ∨ (i=x ∨ S i) ∨ q i v = g then q i v else d) = q x w at t
  rcases Decidable.em (v=w ∨ (i=x ∨ S i) ∨ q i v = g) with p|n
  · rw [if_pos p] at t
    rcases p with l|l|l
    · subst v
      exact ⟨x,Or.inl rfl,a,rfl⟩
    · exact ⟨i,l,e,t⟩
    · exact (b (t.symm.trans l)).elim
  · rw [if_neg n] at t
    exact (k t).elim

theorem protection {d : C} (a : E x w) (b : q x w ≠ g)
    (k : d ≠ q x w) (z : d ≠ g) :
    Guaranteed q E g x w S ↔ Covered q E x w S :=
  ⟨coverNecessary a b k z,coverSuffices⟩

theorem personal {d : C} (a : E x w) (b : q x w ≠ g) (k : d ≠ q x w) (z : d ≠ g) :
    Guaranteed q E g x w (fun _ => False) ↔ Keeps q E x w :=
  (protection a b k z).trans keepIff

/- Every outsider-invariant sufficient condition entails this one. -/
theorem weakestSufficient {d : C} (a : E x w) (b : q x w ≠ g)
    (k : d ≠ q x w) (z : d ≠ g)
    (L : (D → W → C) → Prop) (l : L q)
    (i : ∀ r, Same q r g x w (fun _ => False) → L q → L r)
    (s : ∀ r, Same q r g x w (fun _ => False) → L r → Needs r E g x w) :
    Keeps q E x w :=
  (personal a b k z).mp (fun r h => s r h (i r h l))

end Bearer

#print axioms Bearer.Same
#print axioms Bearer.unchanged
#print axioms Bearer.samePremises
#print axioms Bearer.Guaranteed
#print axioms Bearer.Covered
#print axioms Bearer.Keeps
#print axioms Bearer.coverSuffices
#print axioms Bearer.keepIff
#print axioms Bearer.keepStable
#print axioms Bearer.goldReserved
#print axioms Bearer.justTwo
#print axioms Bearer.twoWithAnchor
#print axioms Bearer.Strip
#print axioms Bearer.stripSame
#print axioms Bearer.coverNecessary
#print axioms Bearer.protection
#print axioms Bearer.personal
#print axioms Bearer.weakestSufficient
