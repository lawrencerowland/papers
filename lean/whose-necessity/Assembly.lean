import Closure
import Indicators

/- One model with two (or many) equivalence classes. Valuation on inadmissible
   inputs is specified purely to separate the vote from range membership. -/
namespace Bearer
open TheoremIV
variable {D W C : Type} (R : W → W → Prop) (E : Property D W) (q : D → W → C) (g : C)

def Rig : Model D W := ⟨R,E,fun X _ => ∀ y v, q y v = g → X y v⟩

structure Checks (M : Model D W) (A : Property D W → Prop) : Prop where
  ax1 : ∀ w X Y, A X → A Y → M.P X w → M.P Y w → M.P (fun x v => X x v ∧ Y x v) w
  ax2a : ∀ w X, A X → (¬ M.P X w ↔ M.P (fun x v => ¬ X x v) w)
  ax2b : ∀ w X, A X → M.P X w → ∀ v, M.R w v → M.P X v
  vote3 : ∀ w, M.P (Scott M A) w
  ax4 : ∀ w X Y, A X → A Y → M.P X w → Entails M X Y w → M.P Y w
  symm : TheoremIV.B M

theorem rigVotes (a : ∀ w, R w w) (b : ∀ w v, R w v → R v w)
    (r : Recurs q E g) : Checks (Rig R E q g) (Admit q) := by
  refine ⟨fun _ _ _ _ _ j k y v t => ⟨j y v t,k y v t⟩,?_,
          fun _ _ _ p _ _ => p,?_,?_,b⟩
  · intro w X e
    obtain ⟨y,_,p⟩ := r w
    exact ⟨fun n i v t u => n (fun j s z => (e i v j s (t.trans z.symm)).mp u),
           fun n h => n y w p (h y w p)⟩
  · intro _ y v t
    apply (direct (Rig R E q g) q y v).mpr
    rw [t]
    exact fun u _ => r u
  · intro w X Y _ e p h z v t
    obtain ⟨y,j,k⟩ := r w
    exact (e y w z v (k.trans t.symm)).mp (h w (a w) y j (p y w k))

theorem licenceIsAll {M : Model D W} {A : Property D W → Prop} (d : Checks M A) :
    Six M A ↔ A (Scott M A) :=
  ⟨fun h => h.ax3.1, fun k => ⟨d.ax1,d.ax2a,d.ax2b,⟨k,d.vote3⟩,d.ax4,d.symm⟩⟩

theorem allTogether (a : ∀ w, R w w) (b : ∀ w v, R w v → R v w) (r : Recurs q E g)
    (m : MatchedCapacities (Rig R E q g) q) (t : Benchmarks (Rig R E q g) q) :
    Six (Rig R E q g) (Admit q) ↔ PersonalVerdict (Rig R E q g) q :=
  (licenceIsAll (rigVotes R E q g a b r)).trans (benchmark _ _ m t)

variable {J : Type} (family : J → D → W → C)
def Joint (x : D) (v : J × W) := family v.1 x v.2
def Within (w v : J × W) := w.1 = v.1
def Pool := Rig Within (Everyone D (J × W)) (Joint family) g

theorem sameRoom : Parallel (Pool g family) := by
  intro w v e u
  change w.1 = v.1 at e
  change (w.1 = u.1 ↔ v.1 = u.1)
  rw [e]

theorem component (x : D) (j : J) (w : W) :
    Flag (Pool g family) (Joint family) x (j,w) ↔ Needs (family j) (Everyone D W) g x w := by
  rw [direct,recurrence]
  constructor
  · intro f v
    exact f (j,v) rfl
  · rintro t ⟨k,v⟩ h
    change j = k at h
    subst k
    exact t v

theorem pooledIff :
    Admit (Joint family) (Flag (Pool g family) (Joint family)) ↔
      ∃ p : C → Prop, ∀ j x w, Needs (family j) (Everyone D W) g x w ↔ p (family j x w) := by
  constructor
  · intro a
    obtain ⟨p,e⟩ := (factors _).mp a
    refine ⟨p,?_⟩
    intro j x w
    rw [← component g family x j w,e]
    exact Iff.rfl
  · rintro ⟨p,h⟩ x ⟨j,w⟩ y ⟨k,v⟩ l
    change family j x w = family k y v at l
    rw [component,component,h,h,l]

open Who Scene Shade
def Pair : Bool → Who → Scene → Shade | false => Relay | true => Loose
def Combined := Pool gold Pair
def CombinedState := Joint Pair

theorem combinedVotes : Checks Combined (Admit CombinedState) := by
  refine rigVotes _ _ _ _ (fun _ => rfl) (fun _ _ e => Eq.symm e) ?_
  rintro ⟨j,v⟩
  cases j
  · exact anchor v
  · exact unchanged comparison anchor v

theorem failsTogether :
    ¬ Admit CombinedState (Flag Combined CombinedState) := by
  intro h
  have s := h Ada (false,now) Ada (true,now) rfl
  have n := (component gold Pair Ada false now).mpr verdicts.1
  exact verdicts.2 ((component gold Pair Ada true now).mp (s.mp n))

theorem noSix : ¬ Six Combined (Admit CombinedState) :=
  fun a => failsTogether ((licenceIsAll combinedVotes).mp a)

theorem withoutNewVotes :
    Six Combined (Admit (Mark Combined CombinedState)) := by
  let r := Mark Combined CombinedState
  have p : Parallel Combined := sameRoom gold Pair
  have fixed : ∀ i v, CombinedState i v = gold → Flag Combined CombinedState i v :=
    fun i v h => combinedVotes.vote3 v i v h
  have m : Combined = Rig Within (Everyone Who (Bool × Scene)) r (gold,True) := by
    have eq : ∀ i v, r i v = (gold,True) ↔ CombinedState i v = gold := by
      intro i v
      exact ⟨fun h => congrArg Prod.fst h,
             fun h => Prod.ext h (propext (iff_true_intro (fixed i v h)))⟩
    have t : Combined.P = (Rig Within (Everyone Who (Bool × Scene)) r (gold,True)).P := by
      funext X v
      apply propext
      exact ⟨fun h i u e => h i u ((eq i u).mp e),
             fun h i u e => h i u ((eq i u).mpr e)⟩
    exact congrArg (fun a => TheoremIV.Model.mk Within (Everyone Who (Bool × Scene)) a) t
  have l : Recurs r (Everyone Who (Bool × Scene)) (gold,True) := by
    intro v
    have e : CombinedState Beacon v = gold := by
      rcases v with ⟨j,v⟩
      cases j <;> cases v <;> rfl
    exact ⟨Beacon,trivial,Prod.ext e (propext (iff_true_intro (fixed _ _ e)))⟩
  have a : Checks Combined (Admit r) := by
    rw [m]
    exact rigVotes _ _ _ _ (fun _ => rfl) (fun _ _ e => Eq.symm e) l
  exact (licenceIsAll a).mpr (onceClosed _ _ p)

end Bearer

#print axioms Bearer.Rig
#print axioms Bearer.Checks
#print axioms Bearer.rigVotes
#print axioms Bearer.licenceIsAll
#print axioms Bearer.allTogether
#print axioms Bearer.Joint
#print axioms Bearer.Within
#print axioms Bearer.Pool
#print axioms Bearer.sameRoom
#print axioms Bearer.component
#print axioms Bearer.pooledIff
#print axioms Bearer.Pair
#print axioms Bearer.Combined
#print axioms Bearer.CombinedState
#print axioms Bearer.combinedVotes
#print axioms Bearer.failsTogether
#print axioms Bearer.noSix
#print axioms Bearer.withoutNewVotes
