import Scott

/- An explicit restriction on the second-order quantifiers. The profile map
   can be specified without mentioning positivity or the modal verdict.
   A cluster here means universal accessibility. -/
namespace Bearer
open TheoremIV
variable {D W C : Type} (q : D → W → C) (E : Property D W) (g : C)

def Test (p : C → Prop) : Property D W := fun x w => p (q x w)
def Admit (X : Property D W) :=
  ∀ x w y v, q x w = q y v → (X x w ↔ X y v)
def Point (c : C) : Property D W := Test q (fun d => d = c)
def Present (c : C) (w : W) := ∃ y, E y w ∧ q y w = c
def Recurs (c : C) := ∀ v, Present q E c v
def Everyone (D W : Type) : Property D W := fun _ _ => True

def Cluster : Model D W :=
  ⟨fun _ _ => True,E,fun X _ => ∀ y v, q y v = g → X y v⟩

def Needs := Scott (Cluster q E g) (Admit q)

theorem tests (p : C → Prop) : Admit q (Test q p) := by
  intro x w y v e
  unfold Test
  rw [e]

theorem factors {X : Property D W} : Admit q X ↔ ∃ p, X = Test q p := by
  constructor
  · intro h
    refine ⟨fun c => ∃ x w, q x w = c ∧ X x w,?_⟩
    funext y v
    apply propext
    exact ⟨fun a => ⟨y,v,rfl,a⟩,fun ⟨x,w,e,a⟩ => (h x w y v e).mp a⟩
  · rintro ⟨p,rfl⟩
    exact tests q p

theorem closedNeg : Complements (Admit q) :=
  fun _ a x w y v e => not_congr (a x w y v e)

theorem closedAnd : Meetings (Admit q) :=
  fun _ _ a b x w y v e => and_congr (a x w y v e) (b x w y v e)

theorem closedAll (F : Property D W → Prop) (f : ∀ X, F X → Admit q X) :
    Admit q (fun x w => ∀ X, F X → X x w) := by
  intro x w y v e
  exact ⟨fun a X h => (f X h x w y v e).mp (a X h),
         fun a X h => (f X h x w y v e).mpr (a X h)⟩

theorem typeEssence (x : D) (w : W) :
    Essence (Cluster q E g) (Admit q) (Point q (q x w)) x w :=
  ⟨rfl,fun _ a b v _ y _ e => (a y v x w e).mpr b⟩

theorem essenceCriterion (x : D) (w : W) (X : Property D W) :
    Essence (Cluster q E g) (Admit q) X x w ↔
    X x w ∧ ∀ y v, E y v → X y v → q y v = q x w := by
  constructor
  · intro h
    exact ⟨h.1,fun y v => h.2 _ (tests q (fun d => d=q x w)) rfl v trivial y⟩
  · rintro ⟨h,k⟩
    exact ⟨h, fun _ a b v _ y z t => (a y v x w (k y v z t)).mpr b⟩

theorem recurrence (x : D) (w : W) :
    Needs q E g x w ↔ Recurs q E (q x w) := by
  constructor
  · intro n v
    exact n _ (tests q (fun c => c=q x w)) (typeEssence q E g x w) v trivial
  · intro h X a f v _
    obtain ⟨y,z,e⟩ := h v
    exact ⟨y,z,(a y v x w e).mpr f.1⟩

theorem internal : Admit q (Needs q E g) := by
  intro x w y v e
  rw [recurrence,recurrence,e]

theorem guardedAgreement (em : Decides) (x : D) (w : W) :
    Guarded (Cluster q (Everyone D W) g) (Admit q) x w ↔
      Needs q (Everyone D W) g x w := by
  rw [guardCost _ _ em (closedNeg q)]
  exact ⟨fun h => h.1,fun n => ⟨n,fun _ _ _ ⟨z,u,t⟩ => ⟨u,trivial,z,trivial,t⟩⟩⟩

theorem election (x : D) (w : W) :
    Elected (Cluster q E g) (Admit q) x w ↔ q x w = g :=
  ⟨fun h => h _ (tests q (fun c => c=g)) (fun _ _ e => e),
   fun e _ _ p => p x w e⟩

theorem electedAdmitted : Admit q (Elected (Cluster q E g) (Admit q)) := by
  intro x w y v e
  rw [election,election,e]

theorem vote (r : Recurs q E g) (p : C → Prop) (w : W) :
    (Cluster q E g).P (Test q p) w ↔ p g := by
  obtain ⟨y,_,e⟩ := r w
  exact ⟨fun h => e ▸ (h y w e : p (q y w)),fun h i t a => (a.symm ▸ h : p (q i t))⟩

/- The six clauses use the restricted range THROUGHOUT. In particular
   Ax3 uses Scott with that range and the derived predicate belongs to it. -/
structure Six (M : Model D W) (A : Property D W → Prop) : Prop where
  ax1 : ∀ w X Y, A X → A Y → M.P X w → M.P Y w → M.P (fun x v => X x v ∧ Y x v) w
  ax2a : ∀ w X, A X → (¬ M.P X w ↔ M.P (fun x v => ¬ X x v) w)
  ax2b : ∀ w X, A X → M.P X w → ∀ v, M.R w v → M.P X v
  ax3 : A (Scott M A) ∧ ∀ w, M.P (Scott M A) w
  ax4 : ∀ w X Y, A X → A Y → M.P X w → Entails M X Y w → M.P Y w
  symm : TheoremIV.B M

theorem six (r : Recurs q E g) : Six (Cluster q E g) (Admit q) := by
  refine ⟨fun _ _ _ _ _ a b y v t => ⟨a y v t,b y v t⟩,?_,
          fun _ _ _ p _ _ => p,⟨internal q E g,?_⟩,?_,fun _ _ _ => trivial⟩
  · intro w X a
    obtain ⟨y,_,b⟩ := r w
    exact ⟨fun n i v t u => n (fun j s z => (a i v j s (t.trans z.symm)).mp u),
           fun n p => n y w b (p y w b)⟩
  · intro _ x v h
    apply (recurrence q E g x v).mpr
    rw [h]
    exact r
  · intro w X Y _ a p h z v t
    obtain ⟨y,j,b⟩ := r w
    exact (a y w z v (b.trans t.symm)).mp (h w trivial y j (p y w b))

theorem intersectionPositive (F : Property D W → Prop) (w : W)
    (p : ∀ X, F X → (Cluster q E g).P X w) :
    (Cluster q E g).P (fun x v => ∀ X, F X → X x v) w :=
  fun x v e X h => p X h x v e

theorem costOfAx3 (w : W) (a : ∃ y v, q y v = g) :
    (Cluster q E g).P (Needs q E g) w ↔ Recurs q E g := by
  obtain ⟨y,v,e⟩ := a
  constructor
  · intro h
    rw [← e]
    exact (recurrence q E _ y v).mp (h y v e)
  · intro r
    exact (six q E g r).ax3.2 w

end Bearer

#print axioms Bearer.Test
#print axioms Bearer.Admit
#print axioms Bearer.Point
#print axioms Bearer.Present
#print axioms Bearer.Recurs
#print axioms Bearer.Everyone
#print axioms Bearer.Cluster
#print axioms Bearer.Needs
#print axioms Bearer.tests
#print axioms Bearer.factors
#print axioms Bearer.closedNeg
#print axioms Bearer.closedAnd
#print axioms Bearer.closedAll
#print axioms Bearer.typeEssence
#print axioms Bearer.essenceCriterion
#print axioms Bearer.recurrence
#print axioms Bearer.internal
#print axioms Bearer.guardedAgreement
#print axioms Bearer.election
#print axioms Bearer.electedAdmitted
#print axioms Bearer.vote
#print axioms Bearer.Six
#print axioms Bearer.six
#print axioms Bearer.intersectionPositive
#print axioms Bearer.costOfAx3
