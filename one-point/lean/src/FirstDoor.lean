import ClockObstruction
import MovingDial
/-! For the common cut, the diary and simultaneous compact entry agree at every start, including exceptional starts. Placement questions can still disagree. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {x y : Tape} {U V K : Set Tape} {t : ℕ} {r : ℕ → ℕ}

theorem cut_at_once (v : y ∈ commonPhase nextBit x) (b : nextBit^[t] y ∈ alignedStarts) :
    nextBit^[t] x ∈ alignedStarts := by
  apply mem_iInter.mpr
  intro i
  have d : nextBit^[t] y ∈ powerFibre nextBit (nextBit^[t] x) (clockSize i) := by
    let A := {z | ∃ n, clockSize i ∣ n ∧ nextBit^[n] x = z}
    let B := {z | ∃ n, clockSize i ∣ n ∧ nextBit^[n] (nextBit^[t] x) = z}
    have p : MapsTo nextBit^[t] A B := by
      rintro _ ⟨n,d,rfl⟩
      exact ⟨n,d,by rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply]⟩
    exact p.closure (continuous_next.iterate t) (v _ (clock_pos i))
  exact power_incl continuous_next (show nextBit^[t] y ∈ powerFibre nextBit origin (clockSize i)
    from mem_iInter.mp b i) (power_back continuous_next tape_minimal (clock_pos i) d)

theorem no_frequent_cut (f : U ⊆ alignedStarts) (x : Tape) :
    ¬ Often (fun t => t ∈ touchesClock nextBit x U) := by
  intro h
  obtain ⟨n,_,_,y,a,b⟩ := h.late 0
  obtain ⟨m,u,_,z,l,g⟩ := h.late (n+1)
  have v : n = m := one_date x (cut_at_once a (f b)) (cut_at_once l (f g))
  omega

theorem cut_entry (o : IsOpen U) (d : frontier U ⊆ alignedStarts) (x : Tape) :
    Diary nextBit x U ∈ central ↔ compactEntry nextBit x U :=
  sparse_edge continuous_next o (no_frequent_cut d x)

theorem first_door (g : largeSteps r) (z : Hue) (x : Tape) :
    Diary nextBit x (dialTarget r z) ∈ central ↔ compactEntry nextBit x (dialTarget r z) := by
  apply cut_entry (window_open _ first_rules.1 first_rules.2 _)
  rw [fixed_boundary g first_rules.1 first_rules.2 (allowance_in z)]
  exact inter_subset_right _ _

theorem same_at_cut (o : IsOpen U) (a : IsOpen V)
    (b : U \ V ⊆ alignedStarts) (e : V \ U ⊆ alignedStarts) (x : Tape) (K : Set Tape) :
    leastEntry nextBit x K U ↔ leastEntry nextBit x K V :=
  ⟨protect_minimal continuous_next o a (no_frequent_cut b x) (no_frequent_cut e x),
    protect_minimal continuous_next a o (no_frequent_cut e x) (no_frequent_cut b x)⟩
end
end Lens

#print axioms Lens.cut_at_once
#print axioms Lens.no_frequent_cut
#print axioms Lens.cut_entry
#print axioms Lens.first_door
#print axioms Lens.same_at_cut
