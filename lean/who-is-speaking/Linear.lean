import Thin

namespace Cell
open Preimage Plan TheoremIV
variable {X : Type} {U : Family X} {A : SubsetOf X} {m : Nat} {V : Nat → SubsetOf X}
  {x : X} {q : Phrase}

def sample (m : Nat) (A : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X)
    (x : X) (q : Phrase) :=
  ∃ C, within C A ∧ C x ∧ U C ∧ meaning C U V q x ∧
    ∃ l : List X, l.length ≤ cost q + 1 ∧
      ∀ y, C y → y ∈ l ∨ code m U V y = picked m U V

theorem smallOutside (em : EM) (u : Ultra U) (a : U A) (e : A x)
    (v : meaning A U V q x) (m : Nat) : sample m A U V x q := by
  let B := fun y => A y ∧ code m U V y = picked m U V
  have b : U (join B x) := u.up (u.meet a (picksCode em u m V)) (fun _ z => .inl z)
  have z : within (join B x) A := by
    rintro y (h|h)
    · exact h.1
    · exact h.symm ▸ e
  obtain ⟨C,⟨k,w⟩,⟨l,n,d⟩,f,g⟩ := thin em u b z V q
  have p := k x (.inr rfl)
  refine ⟨C,w,p,f,(g _ p).mp v,x::l,Nat.succ_le_succ n,?_⟩
  intro y h
  rcases d _ h with (j|j)|j
  · exact .inr j.2
  · exact .inl (List.mem_cons.mpr (.inl j))
  · exact .inl (List.mem_cons_of_mem _ j)

theorem shrunkModel (em : EM) (q : Phrase) (m : Nat) (z : canSay q) :
    ∃ (D : Type) (A : SubsetOf D) (U : Family D) (V : Nat → SubsetOf D) (x : D),
    Ultra U ∧ sample m A U V x q := by
  obtain ⟨D,I,F,P,Z,i,t,_,h,e,v⟩ := z
  have l := acceptsHere h.2.1
  have k := toLocal em l Z i q t e
  rw [restoreHere h.2.1] at k
  exact ⟨D,F i,_,_,t,(l i).1,smallOutside em (l i).1 (l i).2 e (k.mp v) m⟩

theorem few (em : EM) (u : Ultra U) (a : U A) (e : A x)
    (v : meaning A U V q x) {y : X} (g : U (fun z => z = y)) : short (cost q + 2) q := by
  obtain ⟨C,_,b,c,d,l,k,h⟩ := smallOutside em u a e v 0
  let F : Unit → SubsetOf X := fun _ => C
  let L : Unit → Family X := fun _ => U
  let Z : Nat → Property X Unit := fun n z _ => V n z
  have r : Suitable F L := fun _ => ⟨u,c⟩
  have w := (toLocal em r Z () q x b).mpr d
  refine ⟨X,Unit,F,_,Z,(),x,y::l,fun _ => ⟨x,b⟩,makeHere r,b,w,?_,Nat.succ_le_succ k⟩
  intro z j
  rcases h z j with t|t
  · exact List.mem_cons_of_mem _ t
  · have i := t.trans (uniqueWin em u 0 V g).symm
    have p : (code 0 U V z).wins := i.symm ▸ (show (code 0 U V y).wins from g)
    exact List.mem_cons.mpr (.inl (onlyOne em u p g))

theorem linear (em : EM) (q : Phrase) :
    (∃ N, short N q) ↔ short (cost q + 2) q := by
  constructor
  · rintro ⟨N,D,I,A,P,Z,i,y,l,_,h,e,v,b,_⟩
    have a := acceptsHere h.2.1
    have t := toLocal em a Z i q y e
    rw [restoreHere h.2.1] at t
    obtain ⟨_,g⟩ := finiteDecides em (a i).1 l ((a i).1.up (a i).2 b)
    exact few em (a i).1 (a i).2 e (t.mp v) g
  · exact fun h => ⟨_,h⟩

end Cell

#print axioms Cell.sample
#print axioms Cell.smallOutside
#print axioms Cell.shrunkModel
#print axioms Cell.few
#print axioms Cell.linear
