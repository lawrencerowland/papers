import EveryReading
/-! A passing diary with no date whatsoever on which the whole comparison set can enter the open target. Each minimal set loses an exact single point at any date when its entire image is lit. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {c d e : Hue × Hue} {O : Set Tape}
variable {w₀ y₁ x₁ : Tape}

def phaseQuestion (u : Hue) := {y ∈ torch | phaseScreen y ≠ u}

theorem phase_open (u : Hue) : IsOpen (phaseQuestion u) :=
  torch_clopen.2.inter (isOpen_compl_singleton.preimage phase_cont)

theorem omitted_colour (y : Tape) : ∃ u : Hue, ∀ t : ℕ, phaseScreen (nextBit^[t] y) ≠ u := by
  refine ⟨fun t => phaseScreen (nextBit^[t] y) t + 1,fun i e => ?_⟩
  have p := congrFun e i
  have h : (0:Digit) = 1 := add_left_cancel
    ((add_zero (phaseScreen (nextBit^[i] y) i)).trans p)
  exact zero_ne_one h

theorem omitted_closure {u : Hue} (y : Tape)
    (a : ∀ t : ℕ, phaseScreen (nextBit^[t] y) ≠ u) :
    closure (phaseQuestion u) = torch ∧
    Diary nextBit y (phaseQuestion u) = Diary nextBit y torch := by
  constructor
  · refine Subset.antisymm (closure_minimal (fun _ v => v.1) torch_clopen.1) ?_
    intro z h
    apply mem_closure_iff.mpr
    intro U o b
    obtain ⟨t,_,f,g⟩ := tape_minimal y _ (o.inter torch_clopen.2) ⟨z,b,h⟩
    exact ⟨_,f,g,a t⟩
  ext i
  exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,a i⟩⟩

theorem exactly_one_missing (h : K ⊆ torch)
    (e : irredundant nextBit (beginTape blockedBank) K) (t : ℕ) (a : Hue) :
    ∃! y, y ∈ K ∧ phaseScreen (nextBit^[t] y) = a := by
  obtain ⟨B,s,z,i,v,r⟩ := all_minimal.mp ⟨h,e⟩
  rw [r,minimalPlan,other_bank (no_success v),image_univ]
  obtain ⟨g,b⟩ := (phase_unique B s z t).2 a
  refine ⟨_,⟨mem_range_self g,b⟩,?_⟩
  rintro y ⟨⟨q,rfl⟩,w⟩
  exact congrArg _ ((phase_unique B s z t).1 (w.trans b.symm))

theorem never_inside :
    ∃ (x : Tape) (U : Set Tape), x ∈ board ∧ IsOpen U ∧ closure U = torch ∧
      Diary nextBit x U = tapeCalendar ∧ Diary nextBit x U ∈ central ∧
      Chorus.found nextBit x (closure U) ∧
      ∀ K ⊆ closure U, Chorus.carries nextBit x K →
        ∀ t : ℕ, ¬ MapsTo (nextBit^[t]) K U := by
  let x := beginTape blockedBank
  obtain ⟨u,h⟩ := omitted_colour x
  obtain ⟨o,q⟩ := omitted_closure x h
  have b : x ∈ board := mem_range_self _
  have r : Diary nextBit x (phaseQuestion u) = tapeCalendar := q.trans (on_board b).2
  refine ⟨x,phaseQuestion u,b,phase_open _,o,r,by rw [r];exact torch_day,?_,?_⟩
  · exact closure_required continuous_next (by rw [r];exact torch_day)
  intro K l d t p
  rw [o] at l
  obtain ⟨y,g,v⟩ := full_every_time l d t u
  exact (p g).2 v
end
end Lens

#print axioms Lens.phase_open
#print axioms Lens.omitted_colour
#print axioms Lens.omitted_closure
#print axioms Lens.exactly_one_missing
#print axioms Lens.never_inside
