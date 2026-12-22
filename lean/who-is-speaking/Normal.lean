import Checks

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

abbrev Domain (m : Nat) := Table (Sign m) → Sign m → Prop

def decideWith (m : Nat) (S H : Domain m) (qs : List Phrase) :=
  ∀ r u s t, S r s → S u t → alike qs r u s t → (H r s ↔ H u t)

def branch (d ifTrue ifFalse : Phrase) :=
  Phrase.oppositeOf (.both (.oppositeOf (.both d ifTrue)) (.oppositeOf (.both (.oppositeOf d) ifFalse)))

theorem chooseYes {p q : Phrase} (em : EM) (a : eval r d s) :
    eval r (branch d p q) s ↔ eval r p s := by
  constructor
  · intro h
    exact em.dne (fun f => h ⟨fun b => f b.2,fun b => b.1 a⟩)
  · exact fun b h => h.1 ⟨a,b⟩

theorem chooseNo {p q : Phrase} (em : EM) (a : ¬ eval r d s) :
    eval r (branch d p q) s ↔ eval r q s := by
  constructor
  · intro h
    exact em.dne (fun f => h ⟨fun b => a b.1,fun b => f b.2⟩)
  · exact fun b h => h.2 ⟨a,b⟩

theorem withoutHead {qs : List Phrase} {S H : Domain m}
    (a : decideWith m S H (d::qs)) {T : Domain m}
    (b : ∀ r s, T r s → S r s)
    (c : ∀ r u s t, T r s → T u t → (eval r d s ↔ eval u d t)) :
    decideWith m T H qs := by
  intro r u s t x y g
  apply a r u s t (b r s x) (b u t y)
  intro q e
  rcases List.mem_cons.mp e with rfl|v
  · exact c r u s t x y
  · exact g q v

theorem makeTree (em : EM) (k : Nat) (qs : List Phrase) (S H : Domain m)
    (a : decideWith m S H qs) (b : ∀ d, d ∈ qs → withinDepth m k d) :
    ∃ p, withinDepth m k p ∧ ∀ r s, S r s → (eval r p s ↔ H r s) := by
  induction qs generalizing S with
  | nil =>
    rcases em (∃ r s, S r s ∧ H r s) with v|w
    · obtain ⟨u,t,x,y⟩ := v
      refine ⟨.yes,⟨True.intro,Nat.zero_le _⟩,?_⟩
      intro r s z
      have e : alike [] r u s t := by intro d h;cases h
      exact ⟨fun _ => (a r u s t z x e).mpr y,fun _ => True.intro⟩
    · exact ⟨.oppositeOf .yes,⟨True.intro,Nat.zero_le _⟩,fun r s z =>
        ⟨fun h => (h True.intro).elim,fun h _ => w ⟨r,s,z,h⟩⟩⟩
  | cons d qs ih =>
    have f := b d (List.Mem.head _)
    have g := fun u v => b u (List.Mem.tail _ v)
    obtain ⟨p,c,l⟩ := ih (fun r s => S r s ∧ eval r d s)
      (withoutHead a (fun _ _ z => z.1)
       (fun _ _ _ _ x y => ⟨fun _ => y.2,fun _ => x.2⟩)) g
    obtain ⟨q,h,j⟩ := ih (fun r s => S r s ∧ ¬ eval r d s)
      (withoutHead a (fun _ _ z => z.1)
       (fun _ _ _ _ x y => ⟨fun v => (x.2 v).elim,fun v => (y.2 v).elim⟩)) g
    have left : withinDepth m k (.oppositeOf (.both d p)) := paired f c
    have right : withinDepth m k (.oppositeOf (.both (.oppositeOf d) q)) :=
      paired (p:=.oppositeOf d) f h
    refine ⟨branch d p q,paired left right,?_⟩
    intro r s z
    rcases em (eval r d s) with e|e
    · exact (chooseYes em e).trans (l r s ⟨z,e⟩)
    · exact (chooseNo em e).trans (j r s ⟨z,e⟩)

theorem depthTwo (em : EM) (H : Domain m) :
    ∃ p, withinDepth m 2 p ∧ ∀ r s, Legal r → (eval r p s ↔ H r s) := by
  obtain ⟨p,h⟩ := getTests em (alphabet m)
  refine makeTree em 2 p (fun r _ => Legal r) H ?_ h.1
  intro r u s t a b z
  obtain ⟨rfl,rfl⟩ := pinDown em a b h z
  exact Iff.rfl

theorem normal (em : EM) (m : Nat) (q : Phrase) :
    ∃ p, withinDepth m 2 p ∧ ∀ (r : Table (Sign m)) s, Legal r → (eval r p s ↔ eval r q s) :=
  depthTwo em (fun r s => eval r q s)

end Cell

#print axioms Cell.Domain
#print axioms Cell.decideWith
#print axioms Cell.branch
#print axioms Cell.chooseYes
#print axioms Cell.chooseNo
#print axioms Cell.withoutHead
#print axioms Cell.makeTree
#print axioms Cell.depthTwo
#print axioms Cell.normal
