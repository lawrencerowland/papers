import IVBase

/- The definition of an essence and both repairs. The stock of tests is explicit.
   No assumption here about which tests God or a positivist would like. -/
namespace Bearer
open TheoremIV
variable {D W : Type} (M : Model D W) (A : Property D W → Prop)

def Decides := ∀ p : Prop, p ∨ ¬ p

theorem Decides.dne (e : Decides) {p : Prop} (h : ¬¬p) : p :=
  (e p).resolve_right h

def Elected (x : D) (w : W) := ∀ X, A X → M.P X w → X x w

def Essence (X : Property D W) (x : D) (w : W) :=
  X x w ∧ ∀ Y, A Y → Y x w → Entails M X Y w

def Scott (x : D) (w : W) :=
  ∀ X, A X → Essence M A X x w → ∀ v, M.R w v → ∃ y, M.E y v ∧ X y v

def Occurs (X : Property D W) := ∃ x w, X x w

def GuardedEssence (X : Property D W) (x : D) (w : W) :=
  ∀ Y, A Y → Y x w → ∀ v, M.R w v →
    Occurs X ∧ ∀ y, M.E y v → X y v → Y y v

def Guarded (x : D) (w : W) :=
  ∀ X, A X → GuardedEssence M A X x w → ∀ v, M.R w v → ∃ y, M.E y v ∧ X y v

def Reach (w : W) :=
  ∀ X, A X → Occurs X → ∃ v, M.R w v ∧ ∃ y, M.E y v ∧ X y v

def Complements := ∀ X, A X → A (fun y t => ¬ X y t)
def Meetings := ∀ X Y, A X → A Y → A (fun y t => X y t ∧ Y y t)
def Names := ∀ x : D, A (fun z _ => z=x)
def Freeze := ∀ X, A X → ∀ x, A (fun _ t => X x t)
def Reports := ∀ X, A X → A (fun _ t => ∃ y, M.E y t ∧ X y t)
def HasEssence (x : D) (w : W) := ∃ X, A X ∧ Essence M A X x w

theorem guardCost (e : Decides) (neg : Complements A) (x : D) (w : W) :
    Guarded M A x w ↔ Scott M A x w ∧ ((∃ v, M.R w v) → Reach M A w) := by
  constructor
  · intro g
    refine ⟨fun X a f => g X a (fun Y b h v r => ⟨⟨x,w,f.1⟩,f.2 Y b h v r⟩),?_⟩
    rintro ⟨v,r⟩ X b t
    apply e.dne
    intro no
    have a : GuardedEssence M A X x w :=
      fun _ _ _ s l => ⟨t,fun y j z => (no ⟨s,l,y,j,z⟩).elim⟩
    exact no ⟨v,r,g X b a v r⟩
  · rintro ⟨h,k⟩ X a t v r
    apply h X a _ v r
    refine ⟨?_,fun Y b d u l => (t Y b d u l).2⟩
    apply e.dne
    intro n
    have f := t _ (neg X a) n
    obtain ⟨u,l,y,j,b⟩ := k ⟨v,r⟩ X a (f v r).1
    exact (f u l).2 y j b b

/- The only formation rules needed for the short transfer.
   Ask about every Y's current actual instantiation, and freeze one argument. -/
theorem transfer (names : Names A) (meet : Meetings A) (fixed : Freeze A)
    (rep : Reports M A) {x y : D} {w : W} (s : Scott M A x w) (b : M.E y w) :
    Scott M A y w := by
  intro Y l h v r
  let X : Property D W := fun z u => z=x ∧ ∃ t, M.E t u ∧ Y t u
  have m : A X := meet _ _ (names x) (rep Y l)
  have n : Essence M A X x w := by
    refine ⟨⟨rfl,y,b,h.1⟩,?_⟩
    rintro Z a t u j z _ ⟨eq,d,c,f⟩
    exact eq.symm ▸ h.2 _ (fixed Z a x) t u j d c f
  obtain ⟨z,_,_,p⟩ := s X m n v r
  exact p

/- A different sufficient condition. An actual essence at x replaces the
   name and the operation of freezing a subject. -/
theorem anEssenceIsEnough (rep : Reports M A) {x y : D} {w : W}
    (s : Scott M A x w) (ex : HasEssence M A x w) (b : M.E y w) :
    Scott M A y w := by
  obtain ⟨X,a,t⟩ := ex
  intro Y l h v r
  obtain ⟨z,c,d⟩ := s X a t v r
  exact t.2 _ (rep Y l) ⟨y,b,h.1⟩ v r z c d

theorem fullMatch (x : D) (w : W) :
    Scott M (fun _ => True) x w ↔ TheoremIV.NE M x w := by
  constructor
  · intro h X g
    exact h X trivial ⟨g.1,fun Y _ b => g.2 Y b⟩
  · intro h X _ g
    exact h X ⟨g.1,fun Y b => g.2 Y trivial b⟩

end Bearer

#print axioms Bearer.Decides
#print axioms Bearer.Decides.dne
#print axioms Bearer.Elected
#print axioms Bearer.Essence
#print axioms Bearer.Scott
#print axioms Bearer.Occurs
#print axioms Bearer.GuardedEssence
#print axioms Bearer.Guarded
#print axioms Bearer.Reach
#print axioms Bearer.Complements
#print axioms Bearer.Meetings
#print axioms Bearer.Names
#print axioms Bearer.Freeze
#print axioms Bearer.Reports
#print axioms Bearer.HasEssence
#print axioms Bearer.guardCost
#print axioms Bearer.transfer
#print axioms Bearer.anEssenceIsEnough
#print axioms Bearer.fullMatch
