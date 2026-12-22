import Stranger
import Calibration

namespace Bearer
open TheoremIV

def Menu {D W C : Type} (q : D → W → C) (i : D) (c : C) := ∃ v, q i v = c

def Powered {D W C : Type} (q : D → W → C) (i : D) (v : W) := (Menu q i, q i v)

def SameCounts {D W C : Type} (q r : D → W → C) :=
  ∀ i, ∃ f : W → W, (∀ v, f (f v) = v) ∧ ∀ v, r i (f v) = q i v

theorem countsGiveMenu {D W C : Type} {q r : D → W → C} (h : SameCounts q r) :
    Menu q = Menu r := by
  funext i c
  obtain ⟨f,j,p⟩ := h i
  apply propext
  constructor
  · rintro ⟨v,t⟩
    exact ⟨f v,(p v).trans t⟩
  · rintro ⟨v,t⟩
    exact ⟨f v,(p (f v)).symm.trans ((congrArg (r i) (j v)).trans t)⟩

inductive Who where | Ada | Ben | Beacon
  deriving DecidableEq
inductive Scene where | now | near | far
  deriving DecidableEq
inductive Shade where | red | blue | gold
  deriving DecidableEq

open Who Scene Shade

/- Loose differs from Relay in Ben's two future readings alone. The
   scenario names can distinguish worlds even with identical local states. -/
def Relay : Who → Scene → Shade
  | Ada, far => blue
  | Ada, _ => red
  | Ben, far => red
  | Ben, _ => blue
  | Beacon, _ => gold

def Loose : Who → Scene → Shade
  | Ben, near => red
  | Ben, _ => blue
  | i, v => Relay i v

def Trade : Scene → Scene | now => now | near => far | far => near

theorem counts : SameCounts Relay Loose := by
  intro i
  cases i with
  | Ada => exact ⟨id,fun _ => rfl,fun v => by cases v <;> rfl⟩
  | Beacon => exact ⟨id,fun _ => rfl,fun v => by cases v <;> rfl⟩
  | Ben => exact ⟨Trade,fun v => by cases v <;> rfl,fun v => by cases v <;> rfl⟩

theorem comparison : Same Relay Loose gold Ada now (fun _ => False) := by
  refine ⟨?_,?_,fun _ n => n.elim,?_⟩
  · intro i
    cases i <;> rfl
  · intro v
    cases v <;> rfl
  · intro i v
    cases i <;> cases v <;> decide

theorem anchor : Recurs Relay (Everyone Who Scene) gold := by
  intro v
  exact ⟨Beacon,trivial,by cases v <;> rfl⟩

theorem oneGold : (∀ i v, Relay i v = gold ↔ i = Beacon) ∧
    (∀ i v, Loose i v = gold ↔ i = Beacon) := by
  constructor <;> intro i v <;> cases i <;> cases v <;> decide

theorem indicatorLaws :
    Six (Cluster Relay (Everyone Who Scene) gold) (Admit Relay) ∧
    Six (Cluster Loose (Everyone Who Scene) gold) (Admit Loose) :=
  ⟨six _ _ _ anchor,six _ _ _ (unchanged comparison anchor)⟩

theorem verdicts : Needs Relay (Everyone Who Scene) gold Ada now ∧
    ¬ Needs Loose (Everyone Who Scene) gold Ada now := by
  constructor
  · apply (recurrence _ _ _ _ _).mpr
    intro v
    cases v with
    | now => exact ⟨Ada,trivial,rfl⟩
    | near => exact ⟨Ada,trivial,rfl⟩
    | far => exact ⟨Ben,trivial,rfl⟩
  · intro h
    obtain ⟨i,_,k⟩ := (recurrence _ _ _ _ _).mp h far
    cases i <;> cases k

theorem noReport : ¬ Reports (Cluster Loose (Everyone Who Scene) gold) (Admit Loose) := by
  intro h
  have a := h _ (tests Loose (fun c => c = red))
  obtain ⟨i,_,k⟩ := (a Beacon now Beacon far rfl).mp ⟨Ada,trivial,rfl⟩
  cases i <;> cases k

/- N has a calibrated extension in each model. There is no single
   arrangement test for it, even one allowed to read ALL present slots. -/
theorem noSharedTrial :
    ¬ ∃ T : Trial Who Shade,
        Implements T Relay (Needs Relay (Everyone Who Scene) gold) ∧
        Implements T Loose (Needs Loose (Everyone Who Scene) gold) := by
  rintro ⟨T,a,b⟩
  have k := (a Ada now).mp verdicts.1
  have e : (fun i => Relay i now) = (fun i => Loose i now) :=
    funext (fun i => (comparison.here i).symm)
  rw [e] at k
  exact verdicts.2 ((b Ada now).mpr k)

theorem noPrivateFormula :
    ¬ ∃ f : (Who → Shade) → (Scene → Shade) → (Who → Shade → Prop) → Prop,
       ∀ q : Who → Scene → Shade, Recurs q (Everyone Who Scene) gold →
         (Needs q (Everyone Who Scene) gold Ada now ↔
          f (fun i => q i now) (q Ada) (Menu q)) := by
  rintro ⟨f,t⟩
  have h := (t Relay anchor).mp verdicts.1
  have e : (fun i => Relay i now) = (fun i => Loose i now) :=
    funext (fun i => (comparison.here i).symm)
  have k : Relay Ada = Loose Ada := funext (fun i => (comparison.own i).symm)
  rw [e,k,countsGiveMenu counts] at h
  exact verdicts.2 ((t Loose (unchanged comparison anchor)).mpr h)

def Mechanism (c d : Shade) := (c = gold ↔ d = gold)
theorem exactOptions :
    (∀ i v, Menu Relay i = Mechanism (Relay i v)) ∧
    (∀ i v, Menu Loose i = Mechanism (Loose i v)) := by
  have k : ∀ i v, Menu Relay i = Mechanism (Relay i v) := by
    intro i v
    funext c
    apply propext
    constructor
    · rintro ⟨u,rfl⟩
      exact (oneGold.1 i v).trans (oneGold.1 i u).symm
    · intro h
      cases i <;> cases v <;> cases c <;>
        first | exact ⟨now,rfl⟩ | exact ⟨far,rfl⟩ | exact (absurd h (by unfold Mechanism; decide))
  refine ⟨k,?_⟩
  intro i v
  rw [← countsGiveMenu counts,k i v]
  funext c
  apply propext
  unfold Mechanism
  rw [comparison.elected]

theorem enrichedAgreement : Same (Powered Relay) (Powered Loose)
    (Mechanism gold,gold) Ada now (fun _ => False) := by
  refine ⟨?_,?_,fun _ n => n.elim,?_⟩
  · intro i
    unfold Powered
    rw [countsGiveMenu counts,comparison.here]
  · intro v
    unfold Powered
    rw [countsGiveMenu counts,comparison.own]
  · intro i v
    unfold Powered
    rw [← countsGiveMenu counts, Prod.mk.injEq, Prod.mk.injEq,comparison.elected]

theorem enrichUnchanged {D W C : Type} {q : D → W → C} (m : C → C → Prop)
    (h : ∀ i v, Menu q i = m (q i v)) (E : Property D W) (g : C) (x : D) (w : W) :
    Needs (Powered q) E (m g,g) x w ↔ Needs q E g x w := by
  rw [recurrence,recurrence]
  constructor
  · intro t v
    obtain ⟨y,e,k⟩ := t v
    exact ⟨y,e,congrArg Prod.snd k⟩
  · intro t v
    obtain ⟨y,e,k⟩ := t v
    refine ⟨y,e,?_⟩
    unfold Powered
    rw [h y v,h x w,k]

theorem stronger :
    Six (Cluster (Powered Relay) (Everyone Who Scene) (Mechanism gold,gold)) (Admit (Powered Relay)) ∧
    Six (Cluster (Powered Loose) (Everyone Who Scene) (Mechanism gold,gold)) (Admit (Powered Loose)) ∧
    Needs (Powered Relay) (Everyone Who Scene) (Mechanism gold,gold) Ada now ∧
    ¬ Needs (Powered Loose) (Everyone Who Scene) (Mechanism gold,gold) Ada now := by
  have a : Recurs (Powered Relay) (Everyone Who Scene) (Mechanism gold,gold) := by
    intro v
    obtain ⟨i,e,t⟩ := anchor v
    exact ⟨i,e,Prod.ext ((exactOptions.1 i v).trans (congrArg Mechanism t)) t⟩
  rw [enrichUnchanged Mechanism exactOptions.1,enrichUnchanged Mechanism exactOptions.2]
  exact ⟨six _ _ _ a,six _ _ _ (unchanged enrichedAgreement a),verdicts⟩

end Bearer

#print axioms Bearer.Menu
#print axioms Bearer.Powered
#print axioms Bearer.SameCounts
#print axioms Bearer.countsGiveMenu
#print axioms Bearer.Who
#print axioms Bearer.Scene
#print axioms Bearer.Shade
#print axioms Bearer.Relay
#print axioms Bearer.Loose
#print axioms Bearer.Trade
#print axioms Bearer.counts
#print axioms Bearer.comparison
#print axioms Bearer.anchor
#print axioms Bearer.oneGold
#print axioms Bearer.indicatorLaws
#print axioms Bearer.verdicts
#print axioms Bearer.noReport
#print axioms Bearer.noSharedTrial
#print axioms Bearer.noPrivateFormula
#print axioms Bearer.Mechanism
#print axioms Bearer.exactOptions
#print axioms Bearer.enrichedAgreement
#print axioms Bearer.enrichUnchanged
#print axioms Bearer.stronger
