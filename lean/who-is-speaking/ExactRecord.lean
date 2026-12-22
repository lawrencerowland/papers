import Names

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

def again (d : Phrase) :=
  Phrase.existsNow (.both d (.oppositeOf (.essence d)))

theorem askOne (l : Legal r) (n : names s d) (t : Sign m) :
    eval r (.existsNow d) t ↔ r.present s := by
  constructor
  · rintro ⟨v,a,b⟩
    exact (n.2 r l v).mp b ▸ a
  · exact fun a => ⟨s,a,(n.2 r l s).mpr rfl⟩

theorem askTwo (em : EM) (l : Legal r) (n : names s d) (t : Sign m) :
    eval r (again d) t ↔ r.more s := by
  constructor
  · rintro ⟨v,_,a,b⟩
    have e := (n.2 r l v).mp a
    subst v
    exact em.dne (fun z => b ⟨a,z,fun i _ g => (n.2 r l i).mp g⟩)
  · intro a
    exact ⟨s,l.two _ a,(n.2 r l s).mpr rfl,fun z => z.2.1 a⟩

def agree (r u : Table (Sign m)) (s t : Sign m) :=
  ∀ d, uses m d → (eval r d s ↔ eval u d t)

theorem sameSigns (em : EM) (l : Legal r) (k : Legal u)
    (a : agree r u s t) : s = t ∧ r.chosen = u.chosen := by
  obtain ⟨d,h⟩ := describe em t
  obtain ⟨e,j⟩ := describe em u.chosen
  exact ⟨(h.2 r l s).mp ((a d h.1).mpr ((h.2 u k t).mpr rfl)),
    (j.2 r l r.chosen).mp ((a (.positive e) j.1).mpr ((j.2 u k u.chosen).mpr rfl))⟩

theorem sameCounts (em : EM) (l : Legal r) (k : Legal u)
    (a : agree r u s t) (z : Sign m) :
    (r.present z ↔ u.present z) ∧ (r.more z ↔ u.more z) := by
  obtain ⟨d,h⟩ := describe em z
  exact ⟨(askOne l h s).symm.trans ((a (.existsNow d) h.1).trans (askOne k h t)),
     (askTwo em l h s).symm.trans ((a (again d) ⟨h.1,h.1⟩).trans (askTwo em k h t))⟩

theorem complete (em : EM) (l : Legal r) (k : Legal u) :
    agree r u s t ↔ r = u ∧ s = t := by
  constructor
  · intro a
    have b := sameSigns em l k a
    have c := sameCounts em l k a
    have p : r.present = u.present := funext (fun z => propext (c z).1)
    have v : r.more = u.more := funext (fun z => propext (c z).2)
    have f := l.lightOK.trans k.lightOK.symm
    have g := l.winOK.trans k.winOK.symm
    refine ⟨?_,b.1⟩
    have e := b.2
    cases r
    cases u
    cases f
    cases g
    cases p
    cases v
    cases e
    rfl
  · rintro ⟨rfl,rfl⟩
    exact fun _ _ => Iff.rfl

end Cell

#print axioms Cell.again
#print axioms Cell.askOne
#print axioms Cell.askTwo
#print axioms Cell.agree
#print axioms Cell.sameSigns
#print axioms Cell.sameCounts
#print axioms Cell.complete
