import TwinWatch
/-! A closed set that meets each orbit at most once. Every mark in it must report the current clock reading in two specified places for each delay. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {x y : Tape} {t n k i j a b q : ℕ} {B : Bank} {s : Word} {z g w : Hue}

variable (key₀ : Word)

def watchValue (key₀ : Word) (x : Tape) (t b : ℕ) : Digit :=
  if t = 0 then (if key₀ b then 1 else 0) else if atCut t x = b then 1 else 0

def appointment : Set Tape :=
  {x | ∀ t b : ℕ, phaseScreen x (watchIndex t b) = watchValue key₀ x t b ∧
    phaseScreen (nextBit^[t] x) (watchIndex t b+2) = watchValue key₀ x t b}

theorem atCut_cont (i : ℕ) : Continuous (atCut i) := by
  rw [continuous_def]
  intro V _
  have e : atCut i ⁻¹' V = ⋃ b ∈ V, {x | atCut i x = b} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_setOf_eq,exists_prop]
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨_,h,rfl⟩;exact h⟩
  rw [e]
  exact isOpen_iUnion fun b => isOpen_iUnion fun _ => waiting_open _ _

theorem appointment_closed : IsClosed (appointment key₀) := by
  let A := fun t b : ℕ => {x : Tape | phaseScreen x (watchIndex t b) = watchValue key₀ x t b ∧
    phaseScreen (nextBit^[t] x) (watchIndex t b+2) = watchValue key₀ x t b}
  have e : appointment key₀ = ⋂ t, ⋂ b, A t b := by
    ext x
    simp only [appointment,mem_setOf_eq,mem_iInter,A]
  rw [e]
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro b
  have w : Continuous (fun x => watchValue key₀ x t b) :=
    (show Continuous (fun i : ℕ => if t = 0 then (if key₀ b then (1 : Digit) else 0) else if i = b then 1 else 0) from
      continuous_of_discreteTopology).comp (atCut_cont t)
  exact (isClosed_eq ((continuous_apply _).comp phase_cont) w).inter
    (isClosed_eq ((continuous_apply _).comp (phase_cont.comp (continuous_next.iterate t))) w)

theorem one_appointment : transverse nextBit (appointment key₀) := by
  intro x h t d k
  let b := atCut t x
  have j : watchValue key₀ x t b = watchValue key₀ (nextBit^[t] x) t b := by
    rcases watch_stable x t b with a|a
    · exact (h t b).1.symm.trans (a.trans (k t b).1)
    exact (h t b).2.symm.trans (a.trans (k t b).2)
  have l : atCut t (nextBit^[t] x) = b := by
    by_contra u
    rw [watchValue,watchValue,if_neg d.ne',if_neg d.ne',if_pos (rfl : atCut t x = b),if_neg u] at j
    exact one_ne_zero j
  have v := ((when_cut t b _).mp l).1
  rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply] at v
  have a : nextBit^[b] x ∈ cut t := ((when_cut t b _).mp rfl).1
  have p := phase_test continuous_next tape_minimal bulb_cont (clock_pos t) (exact_clock t) a rfl v
  have := Nat.le_of_dvd d p
  have := grows t
  rw [clockSize] at *
  omega

theorem board_skips (a : x ∈ board) (d : 0 < t) : nextBit^[t] x ∉ appointment key₀ := by
  intro h
  let b := atCut t (nextBit^[t] x)
  have i : t ≤ watchIndex t b := by unfold watchIndex;have := Nat.left_le_pair t b;omega
  have u := (h t b).1
  rw [board_tail a d i,watchValue,if_neg d.ne',if_pos (rfl : atCut t (nextBit^[t] x) = b)] at u
  exact zero_ne_one u
end
end Lens

#print axioms Lens.atCut_cont
#print axioms Lens.appointment_closed
#print axioms Lens.one_appointment
#print axioms Lens.board_skips
