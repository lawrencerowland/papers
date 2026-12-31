import AfterReset
/-! Two simultaneous time readings from distinct odd digits. If both change over the same delay, a long clock completes a period too soon. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {x y : Tape} {t n k i j a b q : ℕ} {B : Bank} {s : Word} {z g w : Hue}

theorem before_reset (x : Tape) (n i : ℕ) (h : n ≤ atCut (i+1) x) :
    phaseScreen (nextBit^[n] x) i = phaseScreen x i := by
  have l : atCut (i+1) (nextBit^[n] x) = atCut (i+1) x - n := by
    obtain ⟨u,v⟩ := (when_cut (i+1) _ x).mp rfl
    apply (when_cut _ _ _).mpr
    constructor
    · rw [←iterate_add_apply,Nat.sub_add_cancel h]
      exact u
    intro j e
    rw [←iterate_add_apply]
    exact v _ (by omega)
  rw [phaseScreen,phaseScreen,restartAt,restartAt,l,←iterate_add_apply,Nat.sub_add_cancel h]

def watchIndex (t b : ℕ) := 4 * Nat.pair t b + 5

theorem watch_long (t b : ℕ) : 2*t < clockSize (watchIndex t b + 1) := by
  have a := grows (watchIndex t b+1)
  have w : t ≤ Nat.pair t b := Nat.left_le_pair _ _
  rw [clockSize]
  unfold watchIndex at *
  omega

theorem watch_stable (x : Tape) (t b : ℕ) :
    phaseScreen x (watchIndex t b) = phaseScreen (nextBit^[t] x) (watchIndex t b) ∨
    phaseScreen (nextBit^[t] x) (watchIndex t b+2) =
      phaseScreen (nextBit^[t] (nextBit^[t] x)) (watchIndex t b+2) := by
  let k := watchIndex t b
  by_cases h : t ≤ atCut (k+1) x
  · exact Or.inl (before_reset x t k h).symm
  by_cases e : t ≤ atCut (k+2+1) (nextBit^[t] x)
  · exact Or.inr (before_reset _ _ _ e).symm
  have a := Nat.find_spec (cut_hit (k+1) x)
  have j := Nat.find_spec (cut_hit (k+2+1) (nextBit^[t] x))
  let l := atCut (k+1) x
  let i := atCut (k+2+1) (nextBit^[t] x)
  change nextBit^[l] x ∈ cut (k+1) at a
  change nextBit^[i] (nextBit^[t] x) ∈ cut (k+2+1) at j
  change ¬t ≤ l at h
  change ¬t ≤ i at e
  have p : nextBit^[i+t-l] (nextBit^[l] x) ∈ cut (k+1) := by
    rw [←iterate_add_apply,Nat.sub_add_cancel (by omega : l ≤ i+t),iterate_add_apply]
    exact cut_down (by omega : k+1 ≤ k+2+1) j
  have f := phase_test continuous_next tape_minimal bulb_cont (clock_pos (k+1))
    (exact_clock (k+1)) a rfl p
  have := Nat.le_of_dvd (show 0 < i+t-l by omega) f
  have : 2*t < clockSize (k+1) := watch_long t b
  omega
end
end Lens

#print axioms Lens.before_reset
#print axioms Lens.watch_long
#print axioms Lens.watch_stable
