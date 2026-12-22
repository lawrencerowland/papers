import Crossing

/- A one-subject language. The two binders are possibility with that
   subject fixed and actual existence with that subject rebound. -/
namespace Plan
open TheoremIV Preimage
variable {D W X I : Type} {A : I → SubsetOf X}
  {P : Policy (Signed A)} {Q : Rule X I}

inductive Phrase where
  | atom (n : Nat)
  | yes
  | oppositeOf (u : Phrase)
  | both (u v : Phrase)
  | can (u : Phrase)
  | existsNow (u : Phrase)
  | positive (u : Phrase)
  | essence (u : Phrase)
  | bearer
  | necessary

def interpret (M : Model D W) (V : Nat → Property D W) : Phrase → Property D W
  | .atom n => V n
  | .yes => fun _ _ => True
  | .oppositeOf u => fun x w => ¬ interpret M V u x w
  | .both u v => fun x w => interpret M V u x w ∧ interpret M V v x w
  | .can u => maybe M (interpret M V u)
  | .existsNow u => someone M (interpret M V u)
  | .positive u => fun _ i => M.P (interpret M V u) i
  | .essence u => Ess M (interpret M V u)
  | .bearer => G M
  | .necessary => NE M

def translate (toPeople : Bool) : Phrase → Phrase
  | .atom n => .atom n
  | .yes => .yes
  | .oppositeOf u => .oppositeOf (translate toPeople u)
  | .both u v => .both (translate toPeople u) (translate toPeople v)
  | .can u => .existsNow (translate toPeople u)
  | .existsNow u => .can (translate toPeople u)
  | .positive u => .positive (translate toPeople u)
  | .essence u => .essence (translate toPeople u)
  | .bearer => .bearer
  | .necessary => if toPeople then .essence .yes else .yes

variable {Y : Nat → Property Unit (Signed A)} {Z : Nat → Property X I}

theorem asPeople (u : ∀ i, ∃ x, A i x) (p : five (together A) P)
    (h : ∀ n, matched A (Y n) (Z n)) (d : Phrase) :
    matched A (interpret (one (together A) P) Y d)
      (interpret (here A (pack A P)) Z (translate true d)) := by
  induction d with
  | atom n => exact h n
  | yes => exact fun _ => Iff.rfl
  | oppositeOf _ a => exact fun s => not_congr (a s)
  | both _ _ a b => exact fun s => and_congr (a s) (b s)
  | can _ a => exact oneStep a
  | existsNow _ a => exact oneSubject a
  | positive _ a => exact matchVerdict p a
  | essence _ a => exact matchEssence a
  | bearer => exact sameBearer u p
  | necessary => exact matchNecessary

theorem asPlaces (u : ∀ i, ∃ x, A i x) (p : five (together A) P)
    (h : ∀ n, matched A (Y n) (Z n)) (d : Phrase) :
    matched A (interpret (one (together A) P) Y (translate false d))
      (interpret (here A (pack A P)) Z d) := by
  induction d with
  | atom n => exact h n
  | yes => exact fun _ => Iff.rfl
  | oppositeOf _ a => exact fun s => not_congr (a s)
  | both _ _ a b => exact fun s => and_congr (a s) (b s)
  | can _ a => exact oneSubject a
  | existsNow _ a => exact oneStep a
  | positive _ a => exact matchVerdict p a
  | essence _ a => exact matchEssence a
  | bearer => exact sameBearer u p
  | necessary => exact fun s => ⟨fun _ => atNoDistance s,fun _ => True.intro⟩

theorem fullReturn (u : ∀ i, ∃ x, A i x) (q : Full A Q)
    (h : ∀ n, matched A (Y n) (Z n)) (d : Phrase) :
    matched A (interpret (one (together A) (unpack A Q)) Y (translate false d))
      (interpret (here A Q) Z d) := by
  have a := peopleToRows u q
  have t := asPlaces u a.1 h d
  rw [a.2] at t
  exact t

theorem twoCrossings (u : ∀ i, ∃ x, A i x) (p : five (together A) P)
    (Y : Nat → Property Unit (Signed A)) (d : Phrase) (s : Signed A) :
    interpret (one (together A) P) Y d () s ↔
      interpret (one (together A) P) Y (translate false (translate true d)) () s :=
  let h := fun n => matchPanel A (Y n)
  (asPeople u p h d s).trans (asPlaces u p h (translate true d) s).symm

theorem returnToRoom (u : ∀ i, ∃ x, A i x) (q : Full A Q)
    (Z : Nat → Property X I) (d : Phrase) (i : I) (x : X) (a : A i x) :
    interpret (here A Q) Z d x i ↔
      interpret (here A Q) Z (translate true (translate false d)) x i := by
  let s : Signed A := ⟨(i,x),a⟩
  have h := fun n => matchStrip A (Z n)
  have b := peopleToRows u q
  have r := asPeople u b.1 h (translate false d) s
  rw [b.2] at r
  exact (fullReturn u q h d s).symm.trans r

end Plan

#print axioms Plan.Phrase
#print axioms Plan.interpret
#print axioms Plan.translate
#print axioms Plan.asPeople
#print axioms Plan.asPlaces
#print axioms Plan.fullReturn
#print axioms Plan.twoCrossings
#print axioms Plan.returnToRoom
