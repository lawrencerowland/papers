import PlaceDepth
import Budgets

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

open TheoremIV
variable {D W : Type} {M : Model D W}

/- Recheck the isolation argument of Meydanoğlu, §4, before
   transferring the table theorems. Neither conjunction nor
   persistence is needed for this step. -/
theorem accessibleNE (em : EM) (a : Ax2a M) (j : Ax3 M) (l : Ax4 M) (w : W) :
    ∃ v, M.R w v ∧ ∃ x, M.E x v ∧ NE M x v := by
  apply em.dne
  intro none
  have rev : Entails M (NE M) (fun x i => ¬NE M x i) w :=
    fun i r x e z _ => none ⟨i,r,x,e,z⟩
  exact ((a w _).mpr (l w _ _ (j w) rev)) (j w)

theorem sameWorld {x : D} {v : W} (a : NE M x v) (w : W) (r : M.R v w) :
    w = v := by
  have f : Ess M (fun y i => y=x ∧ i=v) x v := by
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rintro Y y i _ z _ ⟨rfl,rfl⟩
    exact y
  obtain ⟨_,_,_,b⟩ := a _ f _ r
  exact b

theorem isolate (em : EM) (a : Ax2a M) (j : Ax3 M) (l : Ax4 M) (b : B M) (w : W) :
    (∃ x, M.E x w) ∧ ∀ v, M.R w v ↔ w = v := by
  obtain ⟨v,r,x,e,k⟩ := accessibleNE em a j l w
  have u := sameWorld k w (b _ _ r)
  subst v
  exact ⟨⟨x,e⟩,fun y => ⟨fun s => (sameWorld k y s).symm,fun t => t ▸ r⟩⟩

def six (M : Model D W) := B M ∧ Laws M ∧ Ax3 M
def realAt (M : Model D W) (i : W) : SubsetOf D := fun x => M.E x i

theorem forcedFrame (em : EM) (h : six M) :
    M = here (realAt M) M.P ∧ (∀ i, ∃ x, realAt M i x) ∧ Full (realAt M) M.P := by
  have t := isolate em h.2.1.either h.2.2 h.2.1.larger h.1
  have v : M.R = Eq := funext (fun i => funext (fun j => propext ((t i).2 j)))
  have e : M = here (realAt M) M.P := by
    cases M with
    | mk R E P =>
      change R = Eq at v
      subst R
      rfl
  exact ⟨e,fun i => (t i).1,show six (here (realAt M) M.P) from e ▸ h⟩

def general (d : Phrase) :=
  ∃ (D W : Type) (M : Model D W) (V : Nat → Property D W) (i : W) (x : D),
    six M ∧ M.E x i ∧ interpret M V d x i

def atSize (N : Nat) (d : Phrase) :=
  ∃ (D W : Type) (M : Model D W) (V : Nat → Property D W) (i : W) (x : D) (l : List D),
    six M ∧ M.E x i ∧ interpret M V d x i ∧ (∀ y, M.E y i → y ∈ l) ∧ l.length ≤ N

theorem transfer (em : EM) (d : Phrase) : general d ↔ canSay d := by
  constructor
  · rintro ⟨D,W,M,V,i,x,a,b,c⟩
    obtain ⟨g,u,h⟩ := forcedFrame em a
    exact ⟨D,W,_,_,V,i,x,u,h,b,(congrArg (fun L => interpret L V d x i) g).mp c⟩
  · rintro ⟨D,I,A,P,V,i,x,_,h,b,c⟩
    exact ⟨D,I,here A P,V,i,x,h,b,c⟩

theorem boundedTransfer (em : EM) (N : Nat) (d : Phrase) : atSize N d ↔ short N d := by
  constructor
  · rintro ⟨D,W,M,V,i,x,l,a,b,c,t,z⟩
    obtain ⟨g,u,h⟩ := forcedFrame em a
    exact ⟨D,W,_,_,V,i,x,l,u,h,b,(congrArg (fun L => interpret L V d x i) g).mp c,t,z⟩
  · rintro ⟨D,I,A,P,V,i,x,l,_,h,b,c,t,z⟩
    exact ⟨D,I,here A P,V,i,x,l,h,b,c,t,z⟩
end Cell

#print axioms Cell.accessibleNE
#print axioms Cell.sameWorld
#print axioms Cell.isolate
#print axioms Cell.six
#print axioms Cell.realAt
#print axioms Cell.forcedFrame
#print axioms Cell.general
#print axioms Cell.atSize
#print axioms Cell.transfer
#print axioms Cell.boundedTransfer
