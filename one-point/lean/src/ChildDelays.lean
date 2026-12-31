import CutReadings
import PhaseInverse
/-! Placing an origin where an ordinary child starts is incompatible with the two possible readings at the origin. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}

theorem long_list (k : ℕ) : 8 ≤ last k := by
  let F : Bool × Digit → Listing k := fun a =>
    ((a.1,fun _ _ _ => false,fun _ => false,0),fun _ => a.2,0)
  have q : Injective F := by
    intro a b e
    exact Prod.ext (congrArg (fun x : Listing k => x.1.1) e)
      (congrArg (fun x : Listing k => x.2.1 ⟨0,Nat.succ_pos _⟩) e)
  have r : 4 ≤ size k := by
    rw [show 4 = Fintype.card (Bool × Digit) by decide]
    exact Fintype.card_le_of_injective _ q
  have := last_bound k
  omega

theorem first_row (u : Tag) (k : ℕ) : aligned (reel u) 0 k u 0 0 := by
  intro i l
  simp only [framed,Pi.zero_apply,plain,Nat.zero_add,early u l]

theorem ordinary_equal (l : 0 < j) (e : j ≠ 2) (r : j ≤ last k)
    (A : Bank) (s : Word) (z g : Hue) :
    nextBit^[clockSize k*j] origin ∈ torch ↔
      nextBit^[clockSize k*j] (litTape A s z g) ∈ torch := by
  rw [clockSize,Nat.mul_assoc,origin,lit_from,
    lit_now (x:=litTape A s z g) (α:=copyOf A s z g) rfl]
  have q := child_rule (first_row (dark allGraph) (k+1)) l e r
  have w := child_rule (first_row (lit A s z) (k+1)) l e r
  simpa only [Nat.zero_add,copyOf,turn,clear,add_zero] using q.trans w.symm

theorem same_reading (v : reportAt nextBit bulb x = reportAt nextBit bulb y) (i : ℕ) :
    nextBit^[i] x ∈ torch ↔ nextBit^[i] y ∈ torch := by
  rw [←bulb_on,←bulb_on,show bulb (nextBit^[i] x) = bulb (nextBit^[i] y) from congrFun v i]

theorem cannot_shift (l : 0 < j) (e : j ≠ 2) (r : j+3 ≤ last k) :
    ¬ returnsAt nextBit bulb origin (clockSize (k+1)) (clockSize k*j) := by
  intro h
  let V := litTape allGraph (fun _ => false) 0 0
  have b : V ∈ cut (k+1) := mem_iInter.mp (lit_aligned _ _ _ _) _
  obtain ⟨x,g,w⟩ := phase_inverse continuous_next tape_minimal bulb_cont (clock_pos _) h
    (power_start nextBit origin _)
  obtain ⟨y,p,q⟩ := phase_inverse continuous_next tape_minimal bulb_cont (clock_pos _) h b
  have eq : nextBit^[clockSize k*last k] x ∈ torch ↔ nextBit^[clockSize k*last k] y ∈ torch := by
    let i := last k-j
    have v : i+j = last k := Nat.sub_add_cancel (by omega)
    have a := (same_reading w (clockSize k*i)).trans
      ((ordinary_equal (j:=i) (by omega) (by omega) (Nat.sub_le _ _) _ _ _ _).trans
        (same_reading q (clockSize k*i)).symm)
    rwa [← iterate_add_apply,← iterate_add_apply,← Nat.mul_add,v] at a
  have f := (same_reading w 0).symm.trans
    ((rigid_children g p l e (by omega) eq).trans (same_reading q 0))
  exact light_off allGraph (f.mpr (light_on _ _ _ _))

end
end Lens

#print axioms Lens.long_list
#print axioms Lens.first_row
#print axioms Lens.ordinary_equal
#print axioms Lens.same_reading
#print axioms Lens.cannot_shift
