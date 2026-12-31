import BranchPlaces
/-! Restarting a late digit reaches the first neutral block. On a translated section the remaining tail is exactly the difference of colours. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n i j m k t : ℕ} {g h y z w : Hue} {D E : Shade}
variable [Layout] {x v : Tape} {A B : Bank} {s : Word} {K J U V : Set Tape} {r : ℕ → ℕ}


theorem phase_here (h : x ∈ cut (i+1)) : phaseScreen x i = screen x i := by
  have e : atCut (i+1) x = 0 := (when_cut _ _ _).mpr
    ⟨h,fun _ v => (Nat.not_lt_zero _ v).elim⟩
  rw [phaseScreen,restartAt,e,iterate_zero_apply]

theorem restart_first (a : x ∈ alignedStarts) (h : 0 < t) (b : t ≤ clockSize n) :
    restartAt n (nextBit^[t] x) = nextBit^[clockSize n] x := by
  have e : atCut n (nextBit^[t] x) = clockSize n - t := by
    rw [when_cut]
    constructor
    · rw [← iterate_add_apply,Nat.sub_add_cancel b,read_cut a]
    intro j d v
    rw [←iterate_add_apply,read_cut a] at v
    have := Nat.le_of_dvd (show 0 < j+t by omega) v
    omega
  rw [restartAt,e,←iterate_add_apply,Nat.sub_add_cancel b]

theorem neutral_tail {u : Tag} (a : x ∈ alignedStarts) (e : x.val = stream (reel u))
    (h : 0 < t) (b : t ≤ i) : phaseScreen (nextBit^[t] x) i = 0 := by
  have w : t ≤ clockSize (i+1) := by rw [clockSize];have := grows (i+1);omega
  rw [phaseScreen,restart_first a h w,clockSize,read_colour e (dvd_refl _)]
  have l : reel u (p (i+1)) = reel stock 0 := by simpa using neutral u (pos (i+1))
  rw [l]
  rfl

theorem board_tail (a : x ∈ board) (h : 0 < t) (b : t ≤ i) :
    phaseScreen (nextBit^[t] x) i = 0 := by
  obtain ⟨A,rfl⟩ := a
  exact neutral_tail (u:=dark A) (board_aligned (mem_range_self _)) rfl h b

theorem section_tail (B : Bank) (s : Word) (z g : Hue) (h : 0 < t) (b : t ≤ i) :
    phaseScreen (nextBit^[t] (litTape B s z g)) i = g i - z i := by
  have d : (litTape B s z z).val = stream (reel (lit B s z)) := by
    change stream (copyOf B s z z) = _
    apply congrArg stream
    funext j
    rw [copyOf,sub_self,plain]
  rw [phase_translate B s z g t,Pi.add_apply,neutral_tail (lit_aligned _ _ _ _) d h b,
    zero_add,Pi.sub_apply]

theorem section_add (B : Bank) (s : Word) (z : Hue) (t : ℕ) :
    ∃ d : Hue, ∀ g, phaseScreen (nextBit^[t] (litTape B s z g)) = g+d := by
  refine ⟨phaseScreen (nextBit^[t] (litTape B s z z))-z,fun g => ?_⟩
  rw [phase_translate B s z g t,← add_sub_assoc,add_comm,add_sub_assoc]
end
end Lens

#print axioms Lens.phase_here
#print axioms Lens.restart_first
#print axioms Lens.neutral_tail
#print axioms Lens.board_tail
#print axioms Lens.section_tail
#print axioms Lens.section_add
