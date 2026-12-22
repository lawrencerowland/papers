import Occurrences

/- Two ways to read the same table. We compare positivity and the
   actual bearer predicate, hence Theorem IV. No assertion that the
   two structures have the same modal theory. -/
namespace Plan
open TheoremIV Preimage
variable {I X : Type} {A : I → SubsetOf X}

def pack (A : I → SubsetOf X) (P : Policy (Signed A)) : Rule X I :=
  askHere (gather A P)
def unpack (A : I → SubsetOf X) (Q : Rule X I) : Policy (Signed A) :=
  spread A (record Q)
def panel (A : I → SubsetOf X) (Y : Property Unit (Signed A)) : Property X I :=
  fun x i => ∃ s, tag A i x s ∧ Y () s
def strip (A : I → SubsetOf X) (Z : Property X I) : Property Unit (Signed A) :=
  fun _ s => Z (value A s) (index A s)

variable {P : Policy (Signed A)} {Q : Rule X I}
theorem rowsToPeople (h : ∀ i, ∃ x, A i x) (p : five (together A) P) :
    Full A (pack A P) ∧ unpack A (pack A P) = P :=
  ⟨makeHere (collectClass h p),undoGather p⟩

theorem peopleToRows (h : ∀ i, ∃ x, A i x) (q : Full A Q) :
    five (together A) (unpack A Q) ∧ pack A (unpack A Q) = Q := by
  have l := acceptsHere q.2.1
  exact ⟨makeClass l,(congrArg askHere (undoSpread h l)).trans (restoreHere q.2.1)⟩

theorem canTranspose (h : ∀ i, ∃ x, A i x) :
    allowed (together A) ↔ ∃ Q, Full A Q :=
  ⟨fun ⟨_,p⟩ => ⟨_,(rowsToPeople h p).1⟩,fun ⟨_,q⟩ => ⟨_,(peopleToRows h q).1⟩⟩

theorem atTag (s : Signed A) (Y : Property Unit (Signed A)) :
    panel A Y (value A s) (index A s) ↔ Y () s := by
  constructor
  · rintro ⟨t,b,z⟩
    exact (onlyTag _ _ t s b ⟨rfl,rfl⟩) ▸ z
  · exact fun z => ⟨s,⟨rfl,rfl⟩,z⟩

theorem panelJudgement (q : Full A Q) (s : Signed A) (Y : Property Unit (Signed A)) :
    unpack A Q Y s ↔ Q (panel A Y) (index A s) :=
  iff_of_eq (congrFun (congrFun (restoreHere q.2.1) (panel A Y)) (index A s))

theorem stripJudgement (p : five (together A) P) (s : Signed A) (Z : Property X I) :
    pack A P Z (index A s) ↔ P (strip A Z) s := by
  unfold pack askHere
  rw [classReads p s]
  constructor
  · intro z
    apply p.2.larger s _ _ z
    rintro t e ⟨⟩ _ a
    change index A s = index A t at e
    exact (show Z (value A t) (index A t) from e ▸ a)
  · intro z
    apply p.2.larger s _ _ z
    rintro t e ⟨⟩ _ a
    change index A s = index A t at e
    exact (show Z (value A t) (index A s) from e.symm ▸ a)

theorem sameBearer (h : ∀ i, ∃ x, A i x) (p : five (together A) P) (s : Signed A) :
    G (one (together A) P) () s ↔ G (here A (pack A P)) (value A s) (index A s) := by
  constructor
  · intro g Z z
    exact g _ ((stripJudgement p s Z).mp z)
  · intro g Y y
    have t := (panelJudgement (rowsToPeople h p).1 s Y)
    rw [(rowsToPeople h p).2] at t
    exact (atTag s Y).mp (g _ (t.mp y))

theorem sameIV (h : ∀ i, ∃ x, A i x) (p : five (together A) P) (s : Signed A) :
    Th4 (one (together A) P) s ↔ Th4 (here A (pack A P)) (index A s) := by
  constructor
  · rintro ⟨t,e,⟨⟩,_,g⟩
    exact ⟨index A t,e,value A t,t.property,(sameBearer h p t).mp g⟩
  · rintro ⟨j,e,x,a,g⟩
    let t : Signed A := ⟨(j,x),a⟩
    exact ⟨t,e,(),True.intro,(sameBearer h p t).mpr g⟩

end Plan

#print axioms Plan.pack
#print axioms Plan.unpack
#print axioms Plan.panel
#print axioms Plan.strip
#print axioms Plan.rowsToPeople
#print axioms Plan.peopleToRows
#print axioms Plan.canTranspose
#print axioms Plan.atTag
#print axioms Plan.panelJudgement
#print axioms Plan.stripJudgement
#print axioms Plan.sameBearer
#print axioms Plan.sameIV
