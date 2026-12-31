import ScoreGraph
/-! One script for each digit. A single fixed total analytic relation can force any Borel sequence of answers to be its unique output at some input. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}

abbrev Rows := ℕ → Score
def validRows (x : Script) (r s : Rows) :=
  ∀ n, scored (partOf x n) x (r n) (s n)

def printBit (b : Bool) : Digit := if b then 1 else 0
def paintWord (w : Word) : Hue := fun n => printBit (w n)
def spell (x : Hue) : Word := fun n => decide (x n = 1)
theorem spells (x : Hue) : paintWord (spell x) = x := by
  funext n
  rcases (by decide : ∀ a : Digit, a = 0 ∨ a = 1) (x n) with h|h <;>
    simp [paintWord,spell,printBit,h]

def reading (r : Rows) : Hue := paintWord (fun n => r n [])
def forest := {p : Script × Hue | ∃ r s, validRows p.1 r s ∧ p.2 = reading r}

theorem forest_analytic : AnalyticSet forest := by
  letI : MeasurableSpace (Script × Rows × Rows) := borel _
  letI : BorelSpace (Script × Rows × Rows) := ⟨rfl⟩
  let W := {p : Script × Rows × Rows | validRows p.1 p.2.1 p.2.2}
  let f := fun p : Script × Rows × Rows => (p.1,reading p.2.1)
  have e : forest = f '' W := by
    ext p
    constructor
    · rintro ⟨r,s,t,w⟩
      exact ⟨(p.1,r,s),t,Prod.ext rfl w.symm⟩
    · rintro ⟨⟨x,r,s⟩,h,rfl⟩
      exact ⟨_,s,h,rfl⟩
  have c : Continuous printBit := continuous_of_discreteTopology
  have t : Continuous f := continuous_fst.prod_mk (continuous_pi fun i =>
    c.comp ((continuous_apply []).comp ((continuous_apply i).comp continuous_snd.fst)))
  have u (n) : Continuous (fun p : Script × Rows × Rows => partOf p.1 n) :=
    continuous_pi fun i => (continuous_apply (n::i)).comp continuous_fst
  have r : MeasurableSet W :=
    bAll fun n => bAnd (scoreBorel (u n) continuous_fst ((continuous_apply n).comp continuous_snd.fst)
      ((continuous_apply n).comp continuous_snd.snd))
      (scoreBorel (u n) continuous_fst ((continuous_apply n).comp continuous_snd.snd)
      ((continuous_apply n).comp continuous_snd.fst))
  rw [e]
  exact r.analyticSet.image_of_continuous t

theorem forest_total (x : Script) : ∃ z, (x,z) ∈ forest := by
  choose u v w using fun n => always_scored (partOf x n) x
  exact ⟨_,u,v,w,rfl⟩

def byBits (h : Script → Word) := ∀ n, MeasurableSet {x | h x n = true}

theorem pin_down (v : byBits h) : ∃ x, ∀ z, (x,z) ∈ forest ↔ z = paintWord (h x) := by
  choose c b using fun n => all_scripts (v n)
  let x := joint c
  have p (z : Hue) (e : (x,z) ∈ forest) : z = paintWord (h x) := by
    obtain ⟨r,s,t,y⟩ := e
    change z = reading r at y
    rw [y]
    funext n
    have a : r n [] = h x n := Bool.eq_iff_iff.mpr (b n x (r n) (s n) (t n))
    exact congrArg printBit a
  obtain ⟨y,e⟩ := forest_total x
  refine ⟨x,fun z => ⟨p z,fun a => ?_⟩⟩
  rwa [a,(p y e).symm]
end
end Lens

#print axioms Lens.spells
#print axioms Lens.forest_analytic
#print axioms Lens.forest_total
#print axioms Lens.pin_down
