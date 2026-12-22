import CountCells

namespace Cell
open Preimage Plan TheoremIV
variable {m : Nat}

theorem askList (em : EM) (l : List (Fin m → Prop)) :
    ∃ q, uses m q ∧ ∀ (r : Table (Sign m)), Legal r → ∀ t,
      (eval r q t ↔ ∀ w, w ∈ l → r.more ⟨w,False⟩) := by
  induction l with
  | nil =>
    refine ⟨.yes,True.intro,fun _ _ _ => ⟨?_,fun _ => True.intro⟩⟩
    intro _ _ h
    cases h
  | cons w ws ih =>
    obtain ⟨d,b,h⟩ := ih
    obtain ⟨e,n⟩ := describe em (Sign.mk w False)
    refine ⟨.both (again e) d,⟨⟨n.1,n.1⟩,b⟩,?_⟩
    intro r g t
    change (eval r (again e) t ∧ eval r d t) ↔ _
    rw [askTwo em g n t,h r g t]
    constructor
    · rintro ⟨z,v⟩ y u
      rcases List.mem_cons.mp u with rfl | u
      · exact z
      · exact v y u
    · intro a
      exact ⟨a w (List.Mem.head _),fun i v => a i (List.mem_cons_of_mem _ v)⟩

def crowded (q : Phrase) (m : Nat) :=
  uses m q ∧ ∀ (r : Table (Sign m)), Legal r → ∀ t,
    (eval r q t ↔ (∃ s, r.present s ∧ s.wins) ∧ ∀ w, r.more ⟨w,False⟩)

theorem asksAll (em : EM) (m : Nat) : ∃ q, crowded q m := by
  obtain ⟨d,b,h⟩ := askList em (words m)
  refine ⟨.both (.existsNow .bearer) d,⟨True.intro,b⟩,?_⟩
  intro r g t
  change ((∃ s, r.present s ∧ r.winner s) ∧ eval r d t) ↔ _
  rw [g.winOK,h r g t]
  exact and_congr Iff.rfl ⟨fun p w => p w (allWords em m w),fun p w _ => p w⟩

def marked (m : Nat) : Sign m := ⟨fun _ => False,True⟩
def packed (m : Nat) : Table (Sign m) where
  tick := light
  winner := Sign.wins
  present := fun t => t = marked m ∨ ¬ t.wins
  more := fun t => ¬t.wins
  chosen := marked m

theorem legalPacked (m : Nat) : Legal (packed m) := by
  refine ⟨rfl,rfl,.inl rfl,fun _ => Or.inr,?_,?_⟩
  · intro t p v
    exact ⟨p.elim id (fun f => (f v).elim),fun f => f v⟩
  · intro n
    exact (n True.intro).elim

theorem boundSharp (em : EM) (m : Nat) :
    ∃ q, uses m q ∧ short (2^(m+1)+1) q ∧ ∀ N, short N q → 2^(m+1)+1 ≤ N := by
  obtain ⟨q,h⟩ := asksAll em m
  have z := legalPacked m
  refine ⟨q,h.1,smallOfPoint em h.1 ⟨packed m,marked m,z,True.intro,z.chosen,?_⟩,?_⟩
  · exact (h.2 _ z _).mpr ⟨⟨_,z.chosen,True.intro⟩,fun _ => id⟩
  · rintro N ⟨D,I,A,P,V,i,x,l,_,f,a,g,c,k⟩
    have u := acceptsHere f.2.1 i
    have t := (codeTruth em f V q h.1 i x a).mp g
    let v := fun n y => V n y i
    obtain ⟨b,p⟩ := (h.2 _ (legalChart em u.1 u.2 m v) _).mp t
    exact Nat.le_trans (lower em v _ _ l c p b) k

end Cell

#print axioms Cell.askList
#print axioms Cell.crowded
#print axioms Cell.asksAll
#print axioms Cell.marked
#print axioms Cell.packed
#print axioms Cell.legalPacked
#print axioms Cell.boundSharp
