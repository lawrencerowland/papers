import Qualities

/- Calibration is performed on arrangements, not on accessible worlds.
   Finiteness refers to a witness for a yes, not to the population. -/
namespace Bearer
open TheoremIV

variable {D C W : Type}
abbrev Trial (D C : Type) := D → (D → C) → Prop

def OneChange (T : Trial D C) :=
  ∀ x a b i, x ≠ i → (∀ j, j ≠ i → a j = b j) → (T x a ↔ T x b)
def Twins (T : Trial D C) :=
  ∀ x y a, a x = a y → (T x a ↔ T y a)
def FiniteYes (T : Trial D C) :=
  ∀ x a, T x a → ∃ L : List D, ∀ b : D → C, (∀ j, j ∈ L → b j = a j) → T x b
def Stable (T : Trial D C) :=
  ∀ x a b, a x = b x → (T x a ↔ T x b)
def Implements (T : Trial D C) (q : D → W → C) (X : Property D W) :=
  ∀ x w, X x w ↔ T x (fun i => q i w)
def Calibrated (q : D → W → C) (X : Property D W) :=
  ∃ T, Implements T q X ∧ OneChange T ∧ Twins T ∧ FiniteYes T

theorem stableFinite {T : Trial D C} (s : Stable T) : FiniteYes T := by
  intro x a h
  refine ⟨[x], fun b e => (s x a b (e x (List.Mem.head _)).symm).mp h⟩

theorem stableSingle {T : Trial D C} (s : Stable T) : OneChange T :=
  fun x a b _ p f => s x a b (f x p)

theorem toTest {T : Trial D C} (s : Stable T) (d : Twins T)
    {q : D → W → C} {X : Property D W} (e : Implements T q X) : Admit q X := by
  intro x w y v h
  let t := fun _ : D => q x w
  exact (e x w).trans ((s x (fun i => q i w) t rfl).trans ((d x y t rfl).trans
        ((s y t (fun i => q i v) h).trans (e y v).symm)))

theorem calibrate {q : D → W → C} {X : Property D W} (a : Admit q X) :
    ∃ T, Implements T q X ∧ Stable T ∧ Twins T := by
  obtain ⟨p,rfl⟩ := (factors q).mp a
  refine ⟨fun x t => p (t x),fun _ _ => Iff.rfl,?_,?_⟩
  · intro x t u e
    exact iff_of_eq (congrArg p e)
  · intro x y t e
    exact iff_of_eq (congrArg p e)

theorem outright {q : D → W → C} {X : Property D W} :
    Admit q X ↔ ∃ T, Implements T q X ∧ Stable T ∧ Twins T :=
  ⟨calibrate,fun ⟨_,e,s,d⟩ => toTest s d e⟩

variable [cut : (p : Prop) → Decidable p]
theorem patch {T : Trial D C} (h : OneChange T) (x : D) (a b : D → C) (e : a x = b x)
    (L : List D) : ∃ c : D → C, (T x c ↔ T x b) ∧ c x = a x ∧ ∀ j, j ∈ L → c j = a j := by
  induction L with
  | nil => exact ⟨b,Iff.rfl,e.symm,fun _ n => by cases n⟩
  | cons i l ih =>
    obtain ⟨c,u,v,k⟩ := ih
    rcases Decidable.em (x=i) with p|p
    · subst i
      refine ⟨c,u,v,?_⟩
      intro j t
      cases t with
      | head => exact v
      | tail _ t => exact k j t
    · let d := fun j => if j=i then a i else c j
      have f : ∀ j, j ≠ i → d j = c j := fun j n => if_neg n
      refine ⟨d,(h x d c i p f).trans u,(f x p).trans v,?_⟩
      intro j t
      cases t with
      | head => exact if_pos rfl
      | tail _ t =>
        rcases Decidable.em (j=i) with n|n
        · subst j
          exact if_pos rfl
        · exact (f j n).trans (k j t)

theorem finiteToStable {T : Trial D C} (h : OneChange T) (k : FiniteYes T) :
    Stable T := by
  have one : ∀ x a b, a x = b x → T x a → T x b := by
    intro x a b e t
    obtain ⟨L,m⟩ := k x a t
    obtain ⟨c,u,_,f⟩ := patch h x a b e L
    exact u.mp (m c f)
  exact fun x a b e => ⟨one x a b e,one x b a e.symm⟩

theorem licence {q : D → W → C} {X : Property D W} :
    Calibrated q X ↔ Admit q X := by
  constructor
  · rintro ⟨_,u,v,t,k⟩
    exact toTest (finiteToStable v k) t u
  · intro a
    obtain ⟨T,e,s,d⟩ := calibrate a
    exact ⟨T,e,stableSingle s,d,stableFinite s⟩

end Bearer

#print axioms Bearer.Trial
#print axioms Bearer.OneChange
#print axioms Bearer.Twins
#print axioms Bearer.FiniteYes
#print axioms Bearer.Stable
#print axioms Bearer.Implements
#print axioms Bearer.Calibrated
#print axioms Bearer.stableFinite
#print axioms Bearer.stableSingle
#print axioms Bearer.toTest
#print axioms Bearer.calibrate
#print axioms Bearer.outright
#print axioms Bearer.patch
#print axioms Bearer.finiteToStable
#print axioms Bearer.licence
