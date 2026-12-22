import Here

/- One copy of (i,x) for each occurrence of x in row i.
   No representatives have been selected. The occurrence space
   records repeated membership, including overlaps. -/
namespace Plan
open Preimage TheoremIV
variable {I X : Type} {A : I → SubsetOf X}

def together (A : I → SubsetOf X) : Edge (Signed A) :=
  fun s t => index A s = index A t
def tag (A : I → SubsetOf X) (i : I) (x : X) (s : Signed A) :=
  index A s = i ∧ value A s = x
def spread (A : I → SubsetOf X) (L : I → Family X) : Policy (Signed A) :=
  fun Z s => via (tag A (index A s)) (L (index A s)) (Z ())
def gather (A : I → SubsetOf X) (P : Policy (Signed A)) (i : I) : Family X :=
  fun T => ∃ s, index A s = i ∧ unitVote P s (fun y => T (value A y))

theorem tagged {i : I} {x : X} {s : Signed A} (t : tag A i x s) : A i x := by
  obtain ⟨rfl,rfl⟩ := t
  exact s.property

theorem hereTag {i : I} {x : X} (a : A i x) : ∃ s, tag A i x s :=
  ⟨⟨(i,x),a⟩,rfl,rfl⟩

theorem onlyTag (i : I) (x : X) (s t : Signed A)
    (h : tag A i x s) (k : tag A i x t) : s = t :=
  by
    have e : s.val = t.val := Prod.ext (h.1.trans k.1.symm) (h.2.trans k.2.symm)
    cases s
    cases t
    cases e
    rfl

theorem frameS5 (A : I → SubsetOf X) :
    Refl (together A) ∧ Sym (together A) ∧
    ∀ s t u, together A s t → together A t u → together A s u :=
  ⟨fun _ => rfl,fun _ _ e => Eq.symm e,fun _ _ _ h k => Eq.trans h k⟩

variable {L : I → Family X} {P : Policy (Signed A)}

theorem makeClass (l : Suitable A L) : five (together A) (spread A L) := by
  apply localAssembly (frameS5 A).2.1
    (fun s => via (tag A (index A s)) (L (index A s)))
  · intro s
    exact through (l _).1 _ ((l _).1.up (l _).2 (fun _ => hereTag)) (onlyTag _)
  · intro s
    apply (l (index A s)).1.up (l _).2
    intro x a
    obtain ⟨t,b⟩ := hereTag a
    exact ⟨t,b,b.1.symm⟩
  · intro s t e Z q
    change index A s = index A t at e
    rw [← e]
    exact q

theorem classReads (p : five (together A) P) (s : Signed A) :
    gather A P (index A s) = push (value A) (unitVote P s) := by
  funext T
  apply propext
  constructor
  · rintro ⟨t,e,h⟩
    exact p.2.persist t _ h s e
  · exact fun h => ⟨s,rfl,h⟩

theorem collectClass (yes : ∀ i, ∃ x, A i x) (p : five (together A) P) :
    Suitable A (gather A P) := by
  intro i
  obtain ⟨s,rfl⟩ := indexOnto A yes i
  rw [classReads p s]
  have u := extracted p s
  refine ⟨u.pushes _,u.up (requireHere p s) ?_⟩
  intro t h
  exact tagged (s:=t) (A:=A) ⟨Eq.symm h,rfl⟩

theorem undoSpread (yes : ∀ i, ∃ x, A i x) (l : Suitable A L) :
    gather A (spread A L) = L := by
  funext i
  obtain ⟨s,rfl⟩ := indexOnto A yes i
  rw [classReads (makeClass l) s]
  funext S
  apply propext
  constructor
  · intro z
    apply (l _).1.up z
    rintro x ⟨t,e,h⟩
    exact e.2 ▸ h
  · intro z
    apply (l _).1.up ((l _).1.meet (l _).2 z)
    rintro x ⟨a,h⟩
    obtain ⟨t,e⟩ := hereTag a
    exact ⟨t,e,show S (value A t) from e.2.symm ▸ h⟩

theorem undoGather (p : five (together A) P) : spread A (gather A P) = P := by
  funext Z s
  change via (tag A (index A s)) (gather A P (index A s)) (Z ()) = P Z s
  rw [classReads p s]
  apply propext
  constructor
  · intro h
    apply p.2.larger s _ Z h
    rintro t e ⟨⟩ _ ⟨y,w,a⟩
    exact (onlyTag _ _ _ _ w ⟨Eq.symm e,rfl⟩) ▸ a
  · intro h
    apply p.2.larger s Z _ h
    rintro t e ⟨⟩ _ a
    exact ⟨t,⟨Eq.symm e,rfl⟩,a⟩

end Plan

#print axioms Plan.together
#print axioms Plan.tag
#print axioms Plan.spread
#print axioms Plan.gather
#print axioms Plan.tagged
#print axioms Plan.hereTag
#print axioms Plan.onlyTag
#print axioms Plan.frameS5
#print axioms Plan.makeClass
#print axioms Plan.classReads
#print axioms Plan.collectClass
#print axioms Plan.undoSpread
#print axioms Plan.undoGather
