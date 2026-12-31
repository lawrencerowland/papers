import OneTape
/-! A single symbol cannot hide any variation in a one-sided binary start once that start is known to be dark. Two consecutive ones suffice. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}

def singleLight (w : Word) (b : Bool) := {x : Orbit.Phase w | x.val 0 = b}

theorem one_bit {w : Word} {b : Bool} {x y : Orbit.Phase w} {W : Dates}
    (a : x ∈ darkFibre Orbit.step (singleLight w b) W)
    (h : y ∈ darkFibre Orbit.step (singleLight w b) W) : x = y := by
  have d : Diary Orbit.step x (singleLight w b) = Diary Orbit.step y (singleLight w b) :=
    a.2.trans h.2.symm
  apply Subtype.ext
  funext n
  have p : x.val n = b ↔ y.val n = b := by
    by_cases e : n=0
    · subst n
      exact iff_of_false a.1 h.1
    have f := Set.ext_iff.mp d n
    simpa only [Diary,singleLight,mem_setOf,Orbit.evaluate,Nat.add_zero,
      Nat.pos_of_ne_zero e,true_and] using f
  cases b <;> cases f : x.val n <;> cases g : y.val n <;> simp [f,g] at p ⊢

theorem two_bits (x : Tape) : x ∈ torch ↔ x.val 0 = true ∧ x.val 1 = true := Iff.rfl

theorem spot (x : Tape) (n : ℕ) :
    screen x n = 1 ↔ x.val (5*p n + 3) = true := by
  rw [screen,printBit]
  cases x.val (5*p n+3) <;> simp

theorem different : ∃ x ∈ strip, ∃ y ∈ strip, x ≠ y := by
  obtain ⟨f,w⟩ := forecast_family
  have r (z : Hue) : ∃ x ∈ strip, compulsory x z := by
    obtain ⟨x,b⟩ := forces (h:=fun _ => spell z) w (fun i => MeasurableSet.const _)
    rw [spells] at b
    exact ⟨_,(w.2.1 x).2,b⟩
  obtain ⟨x,b,c⟩ := r (dot 0)
  obtain ⟨y,d,e⟩ := r (dot 1)
  refine ⟨x,b,y,d,?_⟩
  rintro rfl
  exact one_ne_zero (dot_inj ((controls_mates c _).mp e.1))
end
end Lens

#print axioms Lens.one_bit
#print axioms Lens.two_bits
#print axioms Lens.spot
#print axioms Lens.different
