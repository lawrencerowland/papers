import ShapeTest
import TapeDiary

/- The two tests in §4, with the quantifiers expanded independently.
   A witness for the positive returns may live in a different system. -/
namespace OnePoint
open Set Function TopologicalSpace Metric

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X} {x : X} {U : Set X}

def minimalMap {Y : Type} [TopologicalSpace Y] (S : Y → Y) :=
  ∀ y V, IsOpen V → V.Nonempty → ∃ n : ℕ, 0 < n ∧ S^[n] y ∈ V

def passes (T : X → X) (x : X) (U : Set X) :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
    (S : Y → Y) (_ : Continuous S) (_ : minimalMap S) (y : Y) (W : Set Y),
    IsOpen W ∧ y ∈ W ∧ ∀ n : ℕ, 0 < n → S^[n] y ∈ W → 0 < n ∧ T^[n] x ∈ U

def boundedWait (P : ℕ → Prop) :=
  ∃ h : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ n ≤ a+h ∧ (0 < n ∧ P n)

def closeToSome (T : X → X) (x : X) (K : Set X) :=
  ∀ ε : ℝ, 0 < ε → boundedWait fun n => ∃ y ∈ K, dist (T^[n] x) (T^[n] y) < ε

theorem openTest (c : Continuous T) (m : minimalMap T) (o : IsOpen U) :
    passes T x U ↔ ∃ V : ℕ → Set X,
      (V 0 = U ∧ Antitone V ∧ (∀ i, IsOpen (V i)) ∧
        ∀ i, boundedWait fun t => ∀ y ∈ V (t+i), T^[t] y ∈ V i) ∧
      closeToSome T x (⋂ i, closure (V i)) :=
  Lens.near_open (x := x) c m o

theorem clopenTest (c : Continuous T) (o : IsClopen U) :
    passes T x U ↔ ∃ K ⊆ U, IsClosed K ∧
      (∀ r : ℝ, 0 < r → boundedWait fun n =>
        T^[n] '' K ⊆ thickening r K ∧ K ⊆ thickening r (T^[n] '' K)) ∧
      closeToSome T x K :=
  Lens.shape_clopen (x := x) c o

open Lens

/-- Requiring visits to a neighbourhood of the original start gives a different answer. -/
theorem differentStart [Layout] :
    let x := beginTape allGraph
    Continuous nextBit ∧ minimalMap nextBit ∧ IsClopen torch ∧ torch.Nonempty ∧
    x ∉ torch ∧ passes nextBit x torch ∧
    ¬ ∃ W : Set Tape, IsOpen W ∧ x ∈ W ∧
      ∀ n : ℕ, 0 < n → nextBit^[n] x ∈ W → nextBit^[n] x ∈ torch := by
  let x := beginTape allGraph
  refine ⟨continuous_next, tape_minimal, torch_clopen,
    ⟨_, light_on allGraph (fun _ => false) 0 0⟩, light_off allGraph, torch_day, ?_⟩
  rintro ⟨W, o, h, r⟩
  obtain ⟨n, p, v, w⟩ := tape_minimal x (W ∩ torchᶜ)
    (o.inter torch_clopen.1.isOpen_compl) ⟨x, h, light_off allGraph⟩
  exact w (r n p v)

end OnePoint

#print axioms OnePoint.openTest
#print axioms OnePoint.clopenTest
#print axioms OnePoint.differentStart
