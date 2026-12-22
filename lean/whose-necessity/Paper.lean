import Instrument
import Stress

/- Whose necessity? The clauses, examples and names in the working paper.
   "Elected" abbreviates possession of every admitted positive property.
   The stock is restricted, even where identity and existence can be
   mentioned in this metalanguage. No modal premise asserts an actual G. -/
namespace Paper
open TheoremIV Bearer

variable {D W C : Type} (M : Model D W) (q : D → W → C)
variable {x : D} {w : W}

theorem fullPoint (a : M.E x w) :
    Scott M (fun _ => True) x w ↔ ∀ v, M.R w v → v = w := by
  constructor
  · intro n v r
    let X : Property D W := fun y u => y = x ∧ u = w
    have ess : Essence M (fun _ => True) X x w := by
      refine ⟨⟨rfl,rfl⟩,?_⟩
      rintro Y _ b u _ y _ ⟨rfl,rfl⟩
      exact b
    obtain ⟨_,_,_,h⟩ := n X trivial ess v r
    exact h
  · intro f X _ t v r
    rw [f v r]
    exact ⟨x,a,t.1⟩

/- A positive profile at one occurrence pins down the whole accessible
   G-extension, whatever function P was used. Symmetry is used backwards. -/
theorem roleAcross (em : Decides) (h : Six M (Admit q))
    (g : Elected M (Admit q) x w) {v : W} (r : M.R w v) (y : D) :
    Elected M (Admit q) y v ↔ q y v = q x w := by
  constructor
  · intro t
    have a := tests q (fun c => c = q x w)
    have p : M.P (Point q (q x w)) w := by
      apply em.dne
      intro n
      exact (g _ (closedNeg q _ a) ((h.ax2a w _ a).mp n)) rfl
    exact t _ a (h.ax2b w _ a p v r)
  · intro b X a p
    exact (a y v x w b).mpr (g X a (h.ax2b v X a p w (h.symm w v r)))

/- An essence constrains its bearers. Nothing here requires the same
   subject to possess it at all other worlds where it exists. -/
theorem roleEssence (em : Decides) (h : Six M (Admit q))
    (g : Elected M (Admit q) x w) (a : Admit q (Elected M (Admit q))) :
    HasEssence M (Admit q) x w ∧ Essence M (Admit q) (Elected M (Admit q)) x w := by
  have t : Essence M (Admit q) (Elected M (Admit q)) x w :=
    ⟨g,fun _ b e _ r y _ z => (b y _ x w ((roleAcross M q em h g r y).mp z)).mpr e⟩
  exact ⟨⟨_,a,t⟩,t⟩

theorem roleSupplied (em : Decides) (h : Six M (Admit q))
    (g : Elected M (Admit q) x w) :
    ∀ v, M.R w v → ∃ y, M.E y v ∧ Elected M (Admit q) y v := by
  intro v r
  have n := g _ h.ax3.1 (h.ax3.2 w)
  obtain ⟨y,a,b⟩ := (direct M q x w).mp n v r
  exact ⟨y,a,(roleAcross M q em h g r y).mpr b⟩

/- Grant positivity of G itself, as a further premise, and the
   conclusion no longer needs to start from any assumed bearer. -/
theorem everyWorld (em : Decides) (h : Six M (Admit q))
    (a : Admit q (Elected M (Admit q))) (p : ∀ u, M.P (Elected M (Admit q)) u) :
    ∀ u, ∃ i, M.E i u ∧ Elected M (Admit q) i u := by
  intro u
  obtain ⟨v,r,i,_,g⟩ := realisation em h (closedNeg q) u _ a (p u)
  exact roleSupplied M q em h g u (h.symm u v r)

theorem sameBearer (em : Decides) (h : Six M (Admit q))
    (g : Elected M (Admit q) x w) :
    (∀ v, M.R w v → M.E x v ∧ Elected M (Admit q) x v) ↔ Stays M q x w := by
  exact ⟨fun a v r => ⟨(a v r).1,(roleAcross M q em h g r x).mp (a v r).2⟩,
         fun a v r => ⟨(a v r).1,(roleAcross M q em h g r x).mpr (a v r).2⟩⟩

/- If each accessible world has at most one actual G, continued service
   by x is equivalent to the absence of a different eligible substitute. -/
theorem soleBearer (em : Decides) (h : Six M (Admit q))
    (g : Elected M (Admit q) x w)
    (u : ∀ v, M.R w v → ∀ i j, M.E i v → M.E j v →
      Elected M (Admit q) i v → Elected M (Admit q) j v → i = j) :
    (∀ v, M.R w v → M.E x v ∧ Elected M (Admit q) x v) ↔ Alone M q x w := by
  constructor
  · intro a v r y b k
    exact u v r y x b (a v r).1 ((roleAcross M q em h g r y).mpr k) (a v r).2
  · intro a
    exact (sameBearer M q em h g).mpr
      ((isolation M q a).mp (g _ h.ax3.1 (h.ax3.2 w)))

/- A positive family need not be finite. This singles out a consequence
   of evaluating P at an actual reference pair under universal access. -/
theorem collective (E : Property D W) (i : D) (b : W) (a : E i b) (u : W)
    (F : Property D W → Prop) (Y : Property D W)
    (p : ∀ X, F X → (At E i b).P X u)
    (k : ∀ v j, E j v → (Y j v ↔ ∀ X, F X → X j v)) :
    (At E i b).P Y u :=
  (k b i a).mpr p

open Who Shade Scene

/- Both tables use the very same P on all intensions, even outside the
   common vocabulary of profile tests. -/
def Fixed := At (Everyone Who Scene) Beacon now

theorem twoTables :
    Six Fixed (Admit Relay) ∧ Six Fixed (Admit Loose) ∧
    Flag Fixed Relay Ada now ∧ ¬ Flag Fixed Loose Ada now ∧
    ∀ i v, (Elected Fixed (Admit Relay) i v ↔ i = Beacon) ∧
           (Elected Fixed (Admit Loose) i v ↔ i = Beacon) := by
  refine ⟨(fixedVote _ _ _ _).mpr anchor,
    (fixedVote _ _ _ _).mpr (unchanged comparison anchor),?_,?_,?_⟩
  · exact (direct Fixed Relay Ada now).mpr
      (fun v _ => (recurrence Relay _ gold Ada now).mp verdicts.1 v)
  · exact fun t => verdicts.2 ((recurrence Loose _ gold Ada now).mpr
      (fun v => (direct Fixed Loose Ada now).mp t v trivial))
  · intro i v
    exact ⟨(fixedBearer Relay _ Beacon i now v).trans (oneGold.1 i v),
           (fixedBearer Loose _ Beacon i now v).trans (oneGold.2 i v)⟩

/- A and B take turns. A third, ordinary, individual is always present.
   In both variants the whole extension of G is admitted and positive. -/
def Turn : Who → Bool → Shade
  | Ada, false | Ben, true => gold
  | Ada, true | Ben, false => blue
  | Beacon, _ => red

def In (i : Who) (v : Bool) := Turn i v ≠ blue
def Holder : Bool → Who | false => Ada | true => Ben
def Booth (E : Property Who Bool) := At E Ada false
def G (E : Property Who Bool) := Elected (Booth E) (Admit Turn)

theorem turnGold (i : Who) (v : Bool) : Turn i v = gold ↔ i = Holder v := by
  cases i <;> cases v <;> decide

theorem turnG (E : Property Who Bool) (i : Who) (v : Bool) :
    G E i v ↔ i = Holder v :=
  (fixedBearer Turn E Ada i false v).trans (turnGold i v)

/- Every local extension, even on the outer domain, is represented.
   Choosing one extension at each world is weaker than a single
   intension realising the same choice throughout. -/
theorem distinguish (v : Bool) (i j : Who) (k : Turn i v = Turn j v) : i = j := by
  cases v <;> cases i <;> cases j <;> first | rfl | cases k

theorem localPowerset (v : Bool) (S : Who → Prop) :
    ∃ X, Admit Turn X ∧ ∀ i, X i v ↔ S i := by
  let p := fun c => ∃ i, Turn i v = c ∧ S i
  refine ⟨Test Turn p,tests _ _,?_⟩
  intro i
  constructor
  · rintro ⟨j,k,s⟩
    exact (distinguish v j i k) ▸ s
  · exact fun s => ⟨i,rfl,s⟩

theorem noRigidName : ¬ Admit Turn (fun i _ => i = Ada) := by
  intro h
  have k : Ben = Ada := (h Ada false Ben true rfl).mp rfl
  cases k

theorem turns (E : Property Who Bool) (a : ∀ v, E (Holder v) v) :
    Six (Booth E) (Admit Turn) ∧ Admit Turn (G E) ∧
    (∀ v, (Booth E).P (G E) v) ∧
    (∀ v, ∃ i, E i v ∧ G E i v ∧ ∀ j, G E j v → j = i) ∧
    ¬ (∃ i, ∀ v, E i v ∧ G E i v) := by
  refine ⟨(fixedVote Turn E Ada false).mpr
    (fun v => ⟨Holder v,a v,(turnGold _ _).mpr rfl⟩),?_,?_,?_,?_⟩
  · intro i u j v e
    unfold G Booth
    rw [fixedBearer,fixedBearer,e]
  · exact fun _ => (turnG E Ada false).mpr rfl
  · exact fun v => ⟨Holder v,a v,(turnG E _ v).mpr rfl,fun j => (turnG E j v).mp⟩
  · rintro ⟨i,b⟩
    have k : Ada = Ben := ((turnG E i false).mp (b false).2).symm.trans
      ((turnG E i true).mp (b true).2)
    cases k

theorem ordinaryAbsent :
    ∀ i v, ¬ In i v ↔ Turn i v = blue := by
  intro i v
  cases i <;> cases v <;> unfold In <;> decide

theorem changingDomain :
    Admit Turn In ∧ Six (Booth In) (Admit Turn) ∧
    In Ada false ∧ G In Ada false ∧ Flag (Booth In) Turn Ada false ∧
    ¬ In Ada true ∧ (∀ v, In Beacon v) ∧ (∀ v, In (Holder v) v) := by
  have a : ∀ v, In (Holder v) v := by intro v; cases v <;> unfold In <;> decide
  have h := (turns In a).1
  have g := (turnG In Ada false).mpr rfl
  exact ⟨tests Turn (fun c => c ≠ blue),h,a false,g,g _ h.ax3.1 (h.ax3.2 false),
    fun t => t rfl,fun v => by cases v <;> unfold In <;> decide,a⟩

theorem constantDomain :
    Six (Booth (Everyone Who Bool)) (Admit Turn) ∧
    Flag (Booth (Everyone Who Bool)) Turn Ada false ∧
    G (Everyone Who Bool) Ada false ∧ ¬ G (Everyone Who Bool) Ada true ∧
    ¬ Stays (Booth (Everyone Who Bool)) Turn Ada false := by
  have h := (turns (Everyone Who Bool) (fun _ => trivial)).1
  have g := (turnG (Everyone Who Bool) Ada false).mpr rfl
  refine ⟨h,g _ h.ax3.1 (h.ax3.2 false),g,fun t => ?_,fun t => ?_⟩
  · have f : Ada = Ben := (turnG _ _ _).mp t
    cases f
  · have f : blue = gold := (t true trivial).2
    cases f

/- Koons, sec. 4, A6. In these examples access is universal.
   At every world, whenever present and present throughout are distinct
   ways of carrying the subject through the box. -/
def Always {I V : Type} (X : Property I V) : Property I V :=
  fun i _ => ∀ v, X i v

def IfPresent {I V : Type} (E X : Property I V) : Property I V :=
  fun i _ => ∀ v, E i v → X i v

def WithExistence {I V : Type} (E X : Property I V) : Property I V :=
  fun i _ => ∀ v, E i v ∧ X i v

theorem fromBox (g : Elected M (Admit q) x w)
    (a : Admit q (Always (Elected M (Admit q))))
    (p : M.P (Always (Elected M (Admit q))) w) :
    ∀ v, Elected M (Admit q) x v :=
  g _ a p

theorem fromStrong (g : Elected M (Admit q) x w)
    (a : Admit q (WithExistence M.E (Elected M (Admit q))))
    (p : M.P (WithExistence M.E (Elected M (Admit q))) w) :
    ∀ v, M.E x v ∧ Elected M (Admit q) x v :=
  g _ a p

theorem emptyBox (E : Property Who Bool) (i : Who) (v : Bool) :
    ¬ Always (G E) i v := by
  intro t
  have k : Ada = Ben := ((turnG E i false).mp (t false)).symm.trans
    ((turnG E i true).mp (t true))
  cases k

theorem failsPlain (E : Property Who Bool) :
    Admit Turn (Always (G E)) ∧ (∀ v, ¬ (Booth E).P (Always (G E)) v) ∧
    Admit Turn (WithExistence E (G E)) ∧ (∀ v, ¬ (Booth E).P (WithExistence E (G E)) v) := by
  have t : ∀ i v, ¬ WithExistence E (G E) i v :=
    fun i v a => emptyBox E i v (fun u => (a u).2)
  exact ⟨fun i v j u _ => iff_of_false (emptyBox E i v) (emptyBox E j u),
    fun _ => emptyBox E Ada false,
    fun i v j u _ => iff_of_false (t i v) (t j u),fun _ => t Ada false⟩

theorem conditionalTest (X : Property Who Bool) (a : Admit Turn X) (i : Who) (u : Bool) :
    IfPresent In X i u ↔ (if i = Beacon then X Beacon false else X Ada false) := by
  cases i with
  | Ada =>
    rw [if_neg (by decide : Ada ≠ Beacon)]
    constructor
    · exact fun t => t false (by unfold In; decide)
    · intro b v k
      cases v
      · exact b
      · exact (k rfl).elim
  | Ben =>
    rw [if_neg (by decide : Ben ≠ Beacon)]
    constructor
    · exact fun t => (a Ben true Ada false rfl).mp (t true (by unfold In; decide))
    · intro b v k
      cases v
      · exact (k rfl).elim
      · exact (a Ben true Ada false rfl).mpr b
  | Beacon =>
    rw [if_pos rfl]
    exact ⟨fun t => t false (by unfold In; decide),
      fun b v _ => (a Beacon v Beacon false (by cases v <;> rfl)).mpr b⟩

theorem allConditional (X : Property Who Bool) (a : Admit Turn X) :
    Admit Turn (IfPresent In X) ∧
    ∀ v, (Booth In).P X v ↔ (Booth In).P (IfPresent In X) v := by
  constructor
  · intro i v j u k
    have red : ∀ y t, Turn y t = red ↔ y = Beacon := by
      intro y t
      cases y <;> cases t <;> decide
    have b : i = Beacon ↔ j = Beacon := by rw [← red i v, ← red j u,k]
    rw [conditionalTest X a i v,conditionalTest X a j u]
    by_cases h : i = Beacon
    · rw [if_pos h,if_pos (b.mp h)]
    · rw [if_neg h,if_neg (fun t => h (b.mpr t))]
  · intro _
    change X Ada false ↔ IfPresent In X Ada false
    rw [conditionalTest X a Ada false, if_neg (by decide : Ada ≠ Beacon)]

end Paper

#print axioms Paper.fullPoint
#print axioms Paper.roleAcross
#print axioms Paper.roleEssence
#print axioms Paper.roleSupplied
#print axioms Paper.everyWorld
#print axioms Paper.sameBearer
#print axioms Paper.soleBearer
#print axioms Paper.collective
#print axioms Paper.Fixed
#print axioms Paper.twoTables
#print axioms Paper.Turn
#print axioms Paper.In
#print axioms Paper.Holder
#print axioms Paper.Booth
#print axioms Paper.G
#print axioms Paper.turnGold
#print axioms Paper.turnG
#print axioms Paper.distinguish
#print axioms Paper.localPowerset
#print axioms Paper.noRigidName
#print axioms Paper.turns
#print axioms Paper.ordinaryAbsent
#print axioms Paper.changingDomain
#print axioms Paper.constantDomain
#print axioms Paper.Always
#print axioms Paper.IfPresent
#print axioms Paper.WithExistence
#print axioms Paper.fromBox
#print axioms Paper.fromStrong
#print axioms Paper.emptyBox
#print axioms Paper.failsPlain
#print axioms Paper.conditionalTest
#print axioms Paper.allConditional
