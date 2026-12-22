import Transpose

/- Properties at occupied cells. A modality with a fixed subject in one
   presentation becomes a quantifier over actual subjects in the other.
   Essence has to account for every property, not just for the atoms. -/
namespace Plan
open Preimage TheoremIV
variable {X I D W : Type} {A : I → SubsetOf X}
  {P : Policy (Signed A)} {Q : Rule X I}

def maybe (M : Model D W) (F : Property D W) : Property D W :=
  fun x w => ∃ v, M.R w v ∧ F x v
def someone (M : Model D W) (F : Property D W) : Property D W :=
  fun _ w => ∃ x, M.E x w ∧ F x w
def matched (A : I → SubsetOf X) (Y : Property Unit (Signed A)) (Z : Property X I) :=
  ∀ s, Y () s ↔ Z (value A s) (index A s)

variable {Y : Property Unit (Signed A)} {Z : Property X I}
theorem matchStrip (A : I → SubsetOf X) (Z : Property X I) :
    matched A (strip A Z) Z := fun _ => Iff.rfl
theorem matchPanel (A : I → SubsetOf X) (Y : Property Unit (Signed A)) :
    matched A Y (panel A Y) := fun s => (atTag s Y).symm

theorem oneStep (h : matched A Y Z) :
    matched A (maybe (one (together A) P) Y) (someone (here A Q) Z) := by
  intro s
  constructor
  · rintro ⟨t,e,v⟩
    change index A s = index A t at e
    exact ⟨value A t,e.symm ▸ t.property,e.symm ▸ (h t).mp v⟩
  · rintro ⟨x,a,v⟩
    let t : Signed A := ⟨(index A s,x),a⟩
    exact ⟨t,rfl,(h t).mpr v⟩

theorem oneSubject (h : matched A Y Z) :
    matched A (someone (one (together A) P) Y) (maybe (here A Q) Z) := by
  intro s
  constructor
  · rintro ⟨⟨⟩,_,v⟩
    exact ⟨_,rfl,(h s).mp v⟩
  · rintro ⟨j,e,v⟩
    change index A s = j at e
    subst j
    exact ⟨(),True.intro,(h s).mpr v⟩

theorem matchVerdict (p : five (together A) P) (h : matched A Y Z) :
    matched A (fun _ s => P Y s) (fun _ i => pack A P Z i) := by
  intro s
  apply Iff.trans _ (stripJudgement p s Z).symm
  exact ⟨fun a => p.2.larger s Y (strip A Z) a (fun t _ _ _ => (h t).mp),
    fun a => p.2.larger s (strip A Z) Y a (fun t _ _ _ => (h t).mpr)⟩

theorem matchEssence (h : matched A Y Z) :
    matched A (Ess (one (together A) P) Y) (Ess (here A Q) Z) := by
  intro s
  constructor
  · intro e
    refine ⟨(h s).mp e.1,?_⟩
    intro F f j k x hx z
    change index A s = j at k
    subst j
    let t : Signed A := ⟨(index A s,x),hx⟩
    exact e.2 (strip A F) f t rfl () True.intro ((h t).mpr z)
  · intro e
    refine ⟨(h s).mpr e.1,?_⟩
    intro F f t k _ _ y
    change index A s = index A t at k
    have j := e.2 (panel A F) ((atTag s F).mpr f)
      (index A t) k (value A t) t.property ((h t).mp y)
    exact (atTag t F).mp j

theorem atNoDistance (s : Signed A) :
    NE (here A Q) (value A s) (index A s) := by
  intro F e j k
  change index A s = j at k
  subst j
  exact ⟨value A s,s.property,e.1⟩

theorem oneSite (s : Signed A) :
    NE (one (together A) P) () s ↔ ∀ t, together A s t → t=s := by
  constructor
  · intro ne t k
    have e : Ess (one (together A) P) (fun _ v => v=s) () s :=
      ⟨rfl,by
        intro F h v _ _ _ b
        change v=s at b
        subst v
        exact h⟩
    obtain ⟨_,_,z⟩ := ne _ e t k
    exact z
  · intro h F e t k
    exact ⟨(),True.intro,(h t k).symm ▸ e.1⟩

theorem matchNecessary :
    matched A (NE (one (together A) P)) (Ess (here A Q) (fun _ _ => True)) := by
  intro s
  apply Iff.trans (oneSite s)
  constructor
  · intro h
    refine ⟨True.intro,?_⟩
    intro F f j k x a _
    change index A s = j at k
    subst j
    let t : Signed A := ⟨(index A s,x),a⟩
    exact (show value A s = x from congrArg (value A) (h t rfl).symm) ▸ f
  · intro e t k
    have eq := e.2 (fun x _ => x=value A s) rfl
      (index A t) k (value A t) t.property True.intro
    exact onlyTag _ _ t s ⟨Eq.symm k,eq⟩ ⟨rfl,rfl⟩

end Plan

#print axioms Plan.maybe
#print axioms Plan.someone
#print axioms Plan.matched
#print axioms Plan.matchStrip
#print axioms Plan.matchPanel
#print axioms Plan.oneStep
#print axioms Plan.oneSubject
#print axioms Plan.matchVerdict
#print axioms Plan.matchEssence
#print axioms Plan.atNoDistance
#print axioms Plan.oneSite
#print axioms Plan.matchNecessary
