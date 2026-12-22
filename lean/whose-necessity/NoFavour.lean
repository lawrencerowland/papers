import Minimal
import Range

/- Existence of a valuation, without privileging a colour or a subject.
   The necessary direction allows ANY valuation of positivity. -/
namespace Bearer
open TheoremIV
variable {D W C : Type} (q : D → W → C) (E : Property D W)

def OpenVote (P : Property D W → W → Prop) : Model D W := ⟨fun _ _ => True,E,P⟩
def Feasible := ∃ P, Six (OpenVote E P) (Admit q)

theorem realisation {M : Model D W} {A : Property D W → Prop} (e : Decides)
    (h : Six M A) (n : Complements A) (w : W) (X : Property D W) (a : A X) (p : M.P X w) :
    ∃ v, M.R w v ∧ ∃ i, M.E i v ∧ X i v := by
  apply e.dne
  intro k
  have b : Entails M X (fun y v => ¬ X y v) w := fun v r i f t _ => k ⟨v,r,i,f,t⟩
  exact (h.ax2a w X a).mpr (h.ax4 w _ _ a (n _ a) p b) p

theorem arbitraryVote (P : Property D W → W → Prop) (x : D) (w : W) :
    Flag (OpenVote E P) q x w ↔ Recurs q E (q x w) := by
  rw [direct]
  exact ⟨fun a v => a v trivial,fun a v _ => a v⟩

theorem unconditional (e : Decides) (w : W) :
    Feasible q E ↔ ∃ x, E x w ∧ Recurs q E (q x w) := by
  constructor
  · rintro ⟨P,a⟩
    obtain ⟨v,_,y,_,n⟩ := realisation e a (closedNeg q) w _ a.ax3.1 (a.ax3.2 w)
    have r := (arbitraryVote q E P y v).mp n
    obtain ⟨x,b,t⟩ := r w
    exact ⟨x,b,by rw [t]; exact r⟩
  · rintro ⟨x,_,r⟩
    exact ⟨(Cluster q E (q x w)).P,six _ _ _ r⟩

theorem noPrivilege (e : Decides) {available : C → C → Prop}
    (a : ExactMenu q available) (b : Batch q) (w : W) :
    Feasible q (Everyone D W) ↔ ∃ x, Locked available (q x w) := by
  rw [unconditional q _ e w]
  constructor
  · rintro ⟨x,_,r⟩
    exact ⟨x,(batchVerdict q e a b (q x w) x w).mp ((recurrence _ _ _ _ _).mpr r)⟩
  · rintro ⟨x,l⟩
    exact ⟨x,trivial,fun v => ⟨x,(exactLock q a x w).mpr l v⟩⟩

theorem everyBearer (e : Decides) {available : C → C → Prop}
    (a : ExactMenu q available) (b : Batch q) (P : Property D W → W → Prop)
    (h : Six (OpenVote (Everyone D W) P) (Admit q)) (x : D) (w : W)
    (l : Elected (OpenVote (Everyone D W) P) (Admit q) x w) :
    Locked available (q x w) ∧ ∀ v, Elected (OpenVote (Everyone D W) P) (Admit q) x v := by
  have n := l _ h.ax3.1 (h.ax3.2 w)
  have r := (arbitraryVote q _ _ x w).mp n
  have k := (batchVerdict q e a b (q x w) x w).mp ((recurrence _ _ _ _ _).mpr r)
  refine ⟨k,?_⟩
  intro v X t yes
  have f := l X t (h.ax2b v X t yes w trivial)
  exact (t x v x w ((exactLock q a x w).mpr k v).2).mpr f

/- The very same ordinary cases with the gold indicator absent.
   The red and blue roles still exchange bearers in the first arrangement. -/
open Shade Who Scene
def Two (p : Who → Scene → Shade) (i : Bool) (v : Scene) := p (if i then Ben else Ada) v

theorem balanced : SameCounts (Two Relay) (Two Loose) :=
  fun i => counts (if i then Ben else Ada)

theorem noImmutable : ∀ i v, ¬ Locked Mechanism (Two Relay i v) ∧
    ¬ Locked Mechanism (Two Loose i v) := by
  have a : ¬ Locked Mechanism red :=
    fun k => absurd (k blue (by unfold Mechanism; decide)) (by decide)
  have b : ¬ Locked Mechanism blue :=
    fun k => absurd (k red (by unfold Mechanism; decide)) (by decide)
  intro i v
  cases i <;> cases v <;> constructor <;> first | exact a | exact b

theorem movingBearer :
    Six (Cluster (Two Relay) (Everyone Bool Scene) red) (Admit (Two Relay)) ∧
    (∀ i, ∃ v, ¬ Elected (Cluster (Two Relay) (Everyone Bool Scene) red)
                        (Admit (Two Relay)) i v) := by
  constructor
  · apply six
    intro v
    cases v with
    | now => exact ⟨false,trivial,rfl⟩
    | near => exact ⟨false,trivial,rfl⟩
    | far => exact ⟨true,trivial,rfl⟩
  · intro i
    refine ⟨if i then now else far,?_⟩
    rw [election]
    cases i <;> decide

theorem noRecurrenceLoose (i : Bool) (v : Scene) :
    ¬ Recurs (Two Loose) (Everyone Bool Scene) (Two Loose i v) := by
  intro h
  obtain ⟨j,_,p⟩ := h near
  obtain ⟨k,_,r⟩ := h far
  have l := p.trans r.symm
  cases j <;> cases k <;> cases l

theorem consistencySwitch (e : Decides) :
    Feasible (Two Relay) (Everyone Bool Scene) ∧ ¬ Feasible (Two Loose) (Everyone Bool Scene) := by
  refine ⟨⟨_,movingBearer.1⟩,?_⟩
  intro h
  obtain ⟨i,_,a⟩ := (unconditional _ _ e now).mp h
  exact noRecurrenceLoose i now a

theorem responseSwitch (e : Decides) :
    Feasible (BenchReadings (Two Relay)) (Everyone Bool Scene) ∧
    ¬ Feasible (BenchReadings (Two Loose)) (Everyone Bool Scene) := by
  unfold Feasible
  rw [identicalRanges,identicalRanges]
  exact consistencySwitch e

end Bearer

#print axioms Bearer.OpenVote
#print axioms Bearer.Feasible
#print axioms Bearer.realisation
#print axioms Bearer.arbitraryVote
#print axioms Bearer.unconditional
#print axioms Bearer.noPrivilege
#print axioms Bearer.everyBearer
#print axioms Bearer.Two
#print axioms Bearer.balanced
#print axioms Bearer.noImmutable
#print axioms Bearer.movingBearer
#print axioms Bearer.noRecurrenceLoose
#print axioms Bearer.consistencySwitch
#print axioms Bearer.responseSwitch
