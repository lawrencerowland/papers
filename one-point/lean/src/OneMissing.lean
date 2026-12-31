import OneLifetime
/-! Tighten the exceptional set to a single omitted reading on every full section, at every date. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}

def waitBit (i : ℕ) := if i % 4 = 3 then ((i-5)/4).unpair.1 else 0

def shiftedView (x : Tape) : Hue := fun i => phaseScreen (nextBit^[waitBit i] x) i

def wanted (b : Word) (x : Tape) : Hue :=
  fillWatch (watchValue b x) (watchValue b x)

def singleLoss (b : Word) : Set Tape := {x | shiftedView x = wanted b x}

theorem view_cont : Continuous shiftedView := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).comp (phase_cont.comp (continuous_next.iterate (waitBit i)))

theorem wanted_cont (b : Word) : Continuous (wanted b) := by
  have l (t j : ℕ) : Continuous (fun x => watchValue b x t j) :=
    (show Continuous (fun i : ℕ => if t = 0 then (if b j then (1 : Digit) else 0)
      else if i = j then 1 else 0) from continuous_of_discreteTopology).comp (atCut_cont t)
  apply continuous_pi
  intro i
  simp only [wanted,fillWatch,ite_self]
  exact l _ _

theorem loss_closed (b : Word) : IsClosed (singleLoss b) :=
  isClosed_eq view_cont (wanted_cont b)

theorem loss_watch (b : Word) : singleLoss b ⊆ appointment b := by
  intro x h t j
  have a := congrFun (show shiftedView x = wanted b x from h) (watchIndex t j)
  have e := congrFun (show shiftedView x = wanted b x from h) (watchIndex t j+2)
  have i : waitBit (watchIndex t j) = 0 := by
    rw [waitBit,if_neg (by unfold watchIndex;omega)]
  have v : waitBit (watchIndex t j+2) = t := by
    rw [waitBit,if_pos (by unfold watchIndex;omega),watchIndex,
      show (4*t.pair j+5+2-5)/4 = t.pair j by omega,Nat.unpair_pair]
  rw [shiftedView,wanted,fill_first,i,iterate_zero_apply] at a
  rw [shiftedView,wanted,fill_later,v] at e
  exact ⟨a,e⟩

theorem view_translates (B : Bank) (s : Word) (z g : Hue) (t : ℕ) :
    shiftedView (nextBit^[t] (litTape B s z g)) =
      shiftedView (nextBit^[t] (litTape B s z z)) + (g-z) := by
  funext i
  rw [shiftedView,Pi.add_apply,shiftedView,←iterate_add_apply,←iterate_add_apply,
    phase_translate B s z g (waitBit i+t),Pi.add_apply]
end
end Lens

#print axioms Lens.view_cont
#print axioms Lens.wanted_cont
#print axioms Lens.loss_closed
#print axioms Lens.loss_watch
#print axioms Lens.view_translates
