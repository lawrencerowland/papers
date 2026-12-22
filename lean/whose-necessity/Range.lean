import Closure

/- The abstraction by a state need not be assumed. With complement and
   all set-indexed meets it is a representation of the extensional range.
   This is the elementary partition theorem for a complete field of sets. -/
namespace Bearer
open TheoremIV
variable {D W : Type} (M : Model D W) (A : Property D W → Prop)

def Complete := ∀ H : Property D W → Prop, (∀ X, H X → A X) →
    A (fun x w => ∀ X, H X → X x w)
def Signature (x : D) (w : W) (X : Property D W) := A X ∧ X x w
def Atom (x : D) (w : W) : Property D W :=
    fun y v => ∀ X, Signature A x w X → X y v

theorem atomTest (c : Complete A) (x : D) (w : W) : A (Atom A x w) :=
  c _ (fun _ h => h.1)

theorem atomic (c : Complete A) (x : D) (w : W) : HasEssence M A x w :=
  ⟨Atom A x w,atomTest A c x w,fun _ h => h.2,
    fun X a b _ _ _ _ h => h X ⟨a,b⟩⟩

theorem atomMeansSame (em : Decides) (n : Complements A) (x : D) (w : W) (y : D) (v : W) :
    Atom A x w y v ↔ Signature A x w = Signature A y v := by
  constructor
  · intro h
    funext X
    apply propext
    refine ⟨fun g => ⟨g.1,h X g⟩,?_⟩
    rintro ⟨a,t⟩
    exact ⟨a,em.dne (fun b => h _ ⟨n _ a,b⟩ t)⟩
  · intro p X k
    rw [p] at k
    exact k.2

theorem representation (em : Decides) (n : Complements A) (c : Complete A) :
    A = Admit (Signature A) := by
  funext X
  apply propext
  constructor
  · intro a x w y v p
    have l : Signature A x w X ↔ Signature A y v X := iff_of_eq (congrFun p X)
    exact ⟨fun t => (l.mp ⟨a,t⟩).2,fun t => (l.mpr ⟨a,t⟩).2⟩
  · intro t
    let H := fun Y : Property D W => ∃ x w, ¬ X x w ∧ Y = (fun y v => ¬ Atom A x w y v)
    have b : A (fun x w => ∀ Y, H Y → Y x w) := by
      apply c
      rintro Y ⟨x,w,_,rfl⟩
      exact n _ (atomTest _ c x w)
    have f : X = (fun x w => ∀ Y, H Y → Y x w) := by
      funext i u
      apply propext
      constructor
      · rintro h _ ⟨x,w,d,rfl⟩ e
        exact d ((t x w i u ((atomMeansSame A em n x w i u).mp e)).mpr h)
      · intro k
        exact em.dne (fun d => k _ ⟨i,u,d,rfl⟩ (fun _ h => h.2))
    rw [f]
    exact b

theorem completeProfile {C : Type} (q : D → W → C) :
    Complements (Admit q) ∧ Complete (Admit q) :=
  ⟨closedNeg q,closedAll q⟩

/- Koons's test, read with the actualist inclusion of the present paper.
   Possession of an essence suffices. No symmetry or positivity is needed. -/
def Required (w : W) (X : Property D W) :=
  ∀ v, M.R w v → ∃ y, M.E y v ∧ X y v

theorem allTruths {x : D} {w : W} (f : HasEssence M A x w) :
    Scott M A x w ↔ ∀ X, A X → X x w → Required M w X := by
  constructor
  · intro h X a t v r
    obtain ⟨Y,b,k⟩ := f
    obtain ⟨y,e,p⟩ := h Y b k v r
    exact ⟨y,e,k.2 X a t v r y e p⟩
  · exact fun g X a b => g X a b.1

/- Test for one FIXED base point. Its extension is admitted everywhere.
   The pointwise verdict is the diagonal of this two-index expression. -/
def Standard (w : W) : Property D W :=
  fun x u => ∀ X, A X → X x u → Required M w X

theorem diagonal (c : Complete A) (x : D) (w : W) :
    Scott M A x w ↔ Standard M A w x w :=
  allTruths M A (atomic M A c x w)

theorem portable (em : Decides) (n : Complements A) (c : Complete A) (w : W) :
    A (Standard M A w) := by
  have e := representation A em n c
  refine (iff_of_eq (congrFun e (Standard M A w))).mpr ?_
  intro i u j v t
  have k : ∀ X, A X → (X i u ↔ X j v) := by
    intro X a
    exact (show Admit (Signature A) X from e ▸ a) i u j v t
  exact ⟨fun p X h y => p X h ((k X h).mpr y),fun p X h y => p X h ((k X h).mp y)⟩

theorem commonBase (em : Decides) (n : Complements A) (c : Complete A) (b : W)
    (r : ∀ w v, M.R b v ↔ M.R w v) : A (Scott M A) := by
  have e : Scott M A = Standard M A b := by
    funext x w
    apply propext
    rw [diagonal M A c]
    exact ⟨fun k X a j v t => k X a j v ((r w v).mp t),
           fun k X a j v t => k X a j v ((r w v).mpr t)⟩
  rw [e]
  exact portable M A em n c b

theorem reportsForce (c : Complete A) (r : Reports M A) (w : W)
    (x y : D) (a : M.E x w) (b : M.E y w) : Scott M A x w ↔ Scott M A y w :=
  ⟨fun h => anEssenceIsEnough M A r h (atomic M A c x w) b,
   fun h => anEssenceIsEnough M A r h (atomic M A c y w) a⟩

end Bearer

#print axioms Bearer.Complete
#print axioms Bearer.Signature
#print axioms Bearer.Atom
#print axioms Bearer.atomTest
#print axioms Bearer.atomic
#print axioms Bearer.atomMeansSame
#print axioms Bearer.representation
#print axioms Bearer.completeProfile
#print axioms Bearer.Required
#print axioms Bearer.allTruths
#print axioms Bearer.Standard
#print axioms Bearer.diagonal
#print axioms Bearer.portable
#print axioms Bearer.commonBase
#print axioms Bearer.reportsForce
