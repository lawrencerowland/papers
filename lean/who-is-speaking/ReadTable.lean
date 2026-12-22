import Table

namespace Cell
open Plan TheoremIV Preimage

variable {X T I : Type} {A : I → SubsetOf X} {L : I → Family X}
  {V : Nat → Property X I} {label : X → T} {r : Table T}
  {m : Nat} {i : I}

theorem wholePhrase (em : EM) (l : Suitable A L)
    (c : Covers m (A i) (L i) (fun n x => V n x i) label r)
    (d : Phrase) (b : uses m d) (x : X) (a : A i x) :
    interpret (here A (askHere L)) V d x i ↔ eval r d (label x) := by
  induction d generalizing x with
  | atom n => exact c.tick n b x a
  | yes => exact Iff.rfl
  | oppositeOf u ih => exact not_congr (ih b x a)
  | both u v h k => exact and_congr (h b.1 x a) (k b.2 x a)
  | can u ih =>
    constructor
    · rintro ⟨j,e,z⟩
      change i = j at e
      subst j
      exact (ih b x a).mp z
    · intro z
      exact ⟨i,rfl,(ih b x a).mpr z⟩
  | existsNow u ih =>
    exact someoneStep c (p:=fun y => interpret (here A (askHere L)) V u y i)
      (q:=eval r u) (ih b)
  | positive u ih =>
    exact positiveStep em (l i).1 c (p:=fun y => interpret (here A (askHere L)) V u y i)
      (q:=eval r u) (ih b)
  | essence u ih =>
    exact hereEss.trans (essenceStep em c (p:=fun y => interpret (here A (askHere L)) V u y i)
      (q:=eval r u) (ih b) x a)
  | bearer => exact (hereBearer em l i x).trans (c.flag x a)
  | necessary =>
    refine ⟨fun _ => True.intro,?_⟩
    intro _ F z j e
    change i = j at e
    subst j
    exact ⟨x,a,z.1⟩

theorem allRules {P : Rule X I} (em : EM) (h : Full A P)
    (c : Covers m (A i) (record P i) (fun n x => V n x i) label r)
    (d : Phrase) (b : uses m d) (x : X) (a : A i x) :
    interpret (here A P) V d x i ↔ eval r d (label x) := by
  have f := wholePhrase em (acceptsHere h.2.1) (V:=V) c d b x a
  rw [restoreHere h.2.1] at f
  exact f

theorem sameWords (toPeople : Bool) (d : Phrase) :
    uses m (translate toPeople d) ↔ uses m d := by
  induction d with
  | atom n => exact Iff.rfl
  | yes | bearer => exact Iff.rfl
  | oppositeOf _ ih | can _ ih | existsNow _ ih | positive _ ih | essence _ ih => exact ih
  | both u v h k => exact and_congr h k
  | necessary => cases toPeople <;> exact Iff.rfl

theorem readPlaces {P : Policy (Signed A)} (em : EM) (u : ∀ j, ∃ y, A j y)
    (p : five (together A) P) (s : Signed A)
    {Y : Nat → Property Unit (Signed A)} (h : ∀ n, matched A (Y n) (V n))
    (c : Covers m (A (index A s)) (record (pack A P) (index A s))
      (fun n x => V n x (index A s)) label r) (d : Phrase) (b : uses m d) :
    interpret (one (together A) P) Y d () s ↔ eval r (translate true d) (label (value A s)) :=
  (asPeople u p h d s).trans (allRules em (rowsToPeople u p).1 (V:=V) c
    _ ((sameWords true d).mpr b) _ s.property)

end Cell

#print axioms Cell.wholePhrase
#print axioms Cell.allRules
#print axioms Cell.sameWords
#print axioms Cell.readPlaces
