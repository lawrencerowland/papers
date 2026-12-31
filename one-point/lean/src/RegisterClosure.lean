import SeparatingFamily
/-! Add a whole collection of forward yes or no records to a position, then close the graph and take a minimal subsystem. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {ι X : Type} [TopologicalSpace X] {T : X → X}
variable {D : ι → Set X} {x : X}

abbrev Monitored (ι X : Type) := X × (ι → Word)

def enterAll (T : X → X) (D : ι → Set X) (x : X) : Monitored ι X :=
  (x,fun i n => decide (T^[n] x ∈ D i))

def followAll (ι : Type) (T : X → X) (w : Monitored ι X) : Monitored ι X :=
  (T w.1,fun i n => w.2 i (n+1))

def positiveBit (X : Type) (i : ι) := {w : Monitored ι X | w.2 i 0 = true}

def allLimits (T : X → X) (D : ι → Set X) := closure (range (enterAll T D))

theorem continuous_all (ι : Type) (c : Continuous T) : Continuous (followAll ι T) :=
  (c.comp continuous_fst).prod_mk (continuous_pi fun i => continuous_pi fun n =>
    (continuous_apply (n+1)).comp ((continuous_apply i).comp continuous_snd))

theorem next_reading (T : X → X) (D : ι → Set X) (x : X) :
    followAll ι T (enterAll T D x) = enterAll T D (T x) := rfl

theorem all_invariant (c : Continuous T) (D : ι → Set X) :
    MapsTo (followAll ι T) (allLimits T D) (allLimits T D) := by
  apply MapsTo.closure _ (continuous_all ι c)
  rintro _ ⟨y,rfl⟩
  exact ⟨T y,rfl⟩

theorem all_bits (w : Monitored ι X) (n : ℕ) (i : ι) :
    ((followAll ι T)^[n] w).2 i 0 = w.2 i n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,ih]
    rfl

theorem positive_clopen (X : Type) [TopologicalSpace X] (i : ι) :
    IsClopen (positiveBit X i) := by
  have c : Continuous (fun w : Monitored ι X => w.2 i 0) :=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
  exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage c,
    (isOpen_discrete ({true} : Set Bool)).preimage c⟩

theorem read_is_true {w : Monitored ι X} (h : w ∈ allLimits T D)
    (i : ι) (o : IsOpen (D i)) (a : w.1 ∈ D i) : w ∈ positiveBit X i := by
  have b : allLimits T D ⊆ (Prod.fst ⁻¹' (D i)ᶜ) ∪ positiveBit X i := by
    apply closure_minimal _ ((o.isClosed_compl.preimage continuous_fst).union
      (positive_clopen X i).1)
    rintro _ ⟨y,rfl⟩
    by_cases d : y ∈ D i
    · exact Or.inr (decide_eq_true d)
    · exact Or.inl d
  exact (b h).resolve_left (fun k => k a)

theorem read_in_closure {w : Monitored ι X} (h : w ∈ allLimits T D)
    (i : ι) (a : w ∈ positiveBit X i) : w.1 ∈ closure (D i) := by
  have b : allLimits T D ⊆ (positiveBit X i)ᶜ ∪ (Prod.fst ⁻¹' closure (D i)) := by
    apply closure_minimal _ ((positive_clopen X i).2.isClosed_compl.union
      (isClosed_closure.preimage continuous_fst))
    rintro _ ⟨y,rfl⟩
    by_cases d : y ∈ D i
    · exact Or.inr (subset_closure d)
    · exact Or.inl (fun g => d (of_decide_eq_true g))
  exact (b h).resolve_left (fun k => k a)
end
end Lens

#print axioms Lens.continuous_all
#print axioms Lens.next_reading
#print axioms Lens.all_invariant
#print axioms Lens.all_bits
#print axioms Lens.positive_clopen
#print axioms Lens.read_is_true
#print axioms Lens.read_in_closure
