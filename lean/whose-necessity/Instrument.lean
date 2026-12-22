import Decisions

/- Change a sensor, keeping worlds, accessibility and all mechanisms fixed. -/
namespace Bearer
open TheoremIV
variable {D W C B : Type} {q : D → W → C} {r : D → W → B}

theorem moreQuestions (f : Refines q r) {X : Property D W} (h : Admit q X) :
    Admit r X := fun i u j v p => h i u j v (f i u j v p)

theorem refineFlag (M : Model D W) (f : Refines q r) (x : D) (w : W) :
    Flag M r x w → Flag M q x w := by
  rw [direct,direct]
  intro a v b
  obtain ⟨y,t,h⟩ := a v b
  exact ⟨y,t,f _ _ _ _ h⟩

theorem refineVote (e : Decides) (E : Property D W) (f : Refines q r) (w : W) :
    Feasible r E → Feasible q E := by
  rw [unconditional _ E e w,unconditional _ E e w]
  rintro ⟨x,t,p⟩
  refine ⟨x,t,?_⟩
  intro v
  obtain ⟨y,b,h⟩ := p v
  exact ⟨y,b,f _ _ _ _ h⟩

/- The same function P at every resolution, even off the smaller range.
   To make the reference test positive simply evaluate it at one point. -/
def At (E : Property D W) (i : D) (w : W) : Model D W :=
  OpenVote E (fun X _ => X i w)

theorem fixedVote (q : D → W → C) (E : Property D W) (i : D) (w : W) :
    Six (At E i w) (Admit q) ↔ Recurs q E (q i w) := by
  constructor
  · intro h
    exact (arbitraryVote q E (At E i w).P i w).mp (h.ax3.2 w)
  · intro a
    refine ⟨fun _ _ _ _ _ p t => And.intro p t,fun _ _ _ => Iff.rfl,
            fun _ _ _ h _ _ => h,⟨?_,?_⟩,?_,fun _ _ _ => trivial⟩
    · exact internal q E (q i w)
    · exact fun _ => (arbitraryVote q E (At E i w).P i w).mpr a
    · intro u X Y aX m b t
      obtain ⟨j,p,k⟩ := a u
      have h : X j u := by
        exact (aX j u i w k).mpr b
      exact (m j u i w k).mp (t u trivial j p h)

theorem fixedBearer (q : D → W → C) (E : Property D W) (i x : D) (w u : W) :
    Elected (At E i w) (Admit q) x u ↔ q x u = q i w :=
  ⟨fun k => k _ (tests q (fun c => c = q i w)) rfl,
   fun a _ t b => (t x u i w a).mpr b⟩

/- Two copies of each kind. The first bit is a permanent filter,
   the other merely counts copies. The synchronised switch flips hue. -/
abbrev Fittings := Option (Bool × Bool)
open Shade
def Hue : Fittings → Bool → Shade
  | none, _ => gold
  | some (b,_), w => if b=w then red else blue

def Filter : Fittings → Bool
  | none => false
  | some (b,_) => b

def Spectrum (x : Fittings) (w : Bool) := (Hue x w,Filter x)
def Glass := At (Everyone Fittings Bool) none false

theorem finerSpectrum : Refines Hue Spectrum :=
  fun _ _ _ _ e => congrArg Prod.fst e

theorem sharedFilter (b t w : Bool) :
    some (b,t) ≠ some (b,!t) ∧ Spectrum (some (b,t)) w = Spectrum (some (b,!t)) w := by
  cases b <;> cases t <;> exact ⟨by decide,rfl⟩

theorem filterLaw (i : Fittings) (w : Bool) :
    Flag Glass Hue i w ∧ (Flag Glass Spectrum i w ↔ i = none) := by
  rw [direct,direct]
  constructor
  · intro v _
    cases i with
    | none => exact ⟨none,trivial,rfl⟩
    | some p =>
      obtain ⟨b,t⟩ := p
      exact ⟨some (if v=w then b else !b,t),trivial,by cases b <;> cases w <;> cases v <;> rfl⟩
  · constructor
    · intro k
      obtain ⟨j,_,a⟩ := k (!w) trivial
      cases i with
      | none => rfl
      | some p =>
        obtain ⟨b,t⟩ := p
        have o : Spectrum j (!w) ≠ Spectrum (some (b,t)) w := by
          cases j with
          | none => cases b <;> cases w <;> cases t <;> decide
          | some p =>
            obtain ⟨c,z⟩ := p
            cases b <;> cases c <;> cases w <;> cases t <;> cases z <;> decide
        exact (o a).elim
    · intro h v _
      subst i
      exact ⟨none,trivial,rfl⟩

theorem fixedInstallation :
    Six Glass (Admit Hue) ∧ Six Glass (Admit Spectrum) ∧
    ∀ i w, (Elected Glass (Admit Hue) i w ↔ i=none) ∧
           (Elected Glass (Admit Spectrum) i w ↔ i=none) := by
  refine ⟨(fixedVote Hue _ none false).mpr (fun _ => ⟨none,trivial,rfl⟩),
          (fixedVote Spectrum _ none false).mpr (fun _ => ⟨none,trivial,rfl⟩),?_⟩
  intro i w
  unfold Glass
  rw [fixedBearer,fixedBearer]
  cases i with
  | none => cases w <;> decide
  | some p =>
    obtain ⟨b,t⟩ := p
    cases b <;> cases w <;> cases t <;> decide

/- One state machine with two sensors. Reading the permanent mark does
   not let anyone distinguish the two copies of a given lamp. -/
def Flip (h : Shade × Bool) (_ : Unit) := (Button.step h.1 (),h.2)
def Eye : Device (Shade × Bool) Unit Shade := ⟨Prod.fst,Flip⟩
def Prism : Device (Shade × Bool) Unit (Shade × Bool) := ⟨id,Flip⟩

theorem simpleEye (h : Shade × Bool) (u : List Unit) :
    Response Eye h u = Response Button h.1 u := by
  induction u generalizing h with
  | nil => rfl
  | cons i _ ih => exact ih (Flip h i)

theorem sensors (x y : Fittings) (w v : Bool) :
    (Unseen Eye (Spectrum x w) (Spectrum y v) ↔ Hue x w = Hue y v) ∧
    (Unseen Prism (Spectrum x w) (Spectrum y v) ↔ Spectrum x w = Spectrum y v) := by
  refine ⟨⟨fun h => congrFun h [],?_⟩,⟨fun h => congrFun h [],fun h => congrArg _ h⟩⟩
  intro h
  apply funext
  intro a
  rw [simpleEye,simpleEye]
  exact congrArg (fun z => Response Button z a) h

theorem commonSwitch (i : Fittings) (w : Bool) :
    Spectrum i (!w) = Flip (Spectrum i w) () := by
  cases i with
  | none => rfl
  | some p =>
    obtain ⟨b,t⟩ := p
    cases b <;> cases w <;> rfl

theorem localMenu (i : Fittings) (w : Bool) (h : Shade × Bool) :
    Menu Spectrum i h ↔ ∃ u, Run Prism (Spectrum i w) u = h := by
  constructor
  · rintro ⟨v,rfl⟩
    have eq : v=w ∨ v=(!w) := by cases v <;> cases w <;> decide
    rcases eq with rfl | e
    · exact ⟨[],rfl⟩
    · exact ⟨[()],by rw [e,commonSwitch];rfl⟩
  · rintro ⟨u,k⟩
    subst h
    induction u generalizing w with
    | nil => exact ⟨w,rfl⟩
    | cons a u ih =>
      cases a
      have t := ih (!w)
      rw [commonSwitch] at t
      exact t

end Bearer

#print axioms Bearer.moreQuestions
#print axioms Bearer.refineFlag
#print axioms Bearer.refineVote
#print axioms Bearer.At
#print axioms Bearer.fixedVote
#print axioms Bearer.fixedBearer
#print axioms Bearer.Fittings
#print axioms Bearer.Hue
#print axioms Bearer.Filter
#print axioms Bearer.Spectrum
#print axioms Bearer.Glass
#print axioms Bearer.finerSpectrum
#print axioms Bearer.sharedFilter
#print axioms Bearer.filterLaw
#print axioms Bearer.fixedInstallation
#print axioms Bearer.Flip
#print axioms Bearer.Eye
#print axioms Bearer.Prism
#print axioms Bearer.simpleEye
#print axioms Bearer.sensors
#print axioms Bearer.commonSwitch
#print axioms Bearer.localMenu
