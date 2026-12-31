import ReadingPhase
import TapeDiary
import LampLogic
/-! All distinguished words, including every lit section, start at the same cut at every level. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}

def bulb (x : Tape) := decide (x ∈ torch)
def origin := beginTape allGraph
def clockSize (k : ℕ) := 5*p k
def cut (k : ℕ) := powerFibre nextBit origin (clockSize k)
def alignedStarts : Set Tape := ⋂ k, cut k

theorem bulb_cont : Continuous bulb := chooseBit torch_clopen
theorem bulb_on (x : Tape) : bulb x = true ↔ x ∈ torch := decide_eq_true_iff _
theorem clock_pos (k : ℕ) : 0 < clockSize k := Nat.mul_pos (by decide) (pos _)
theorem clock_step (k : ℕ) : clockSize (k+1) = clockSize k * (last k+1) := by
  rw [clockSize,clockSize,period,Nat.mul_assoc]
theorem clock_chain (b : k ≤ l) : clockSize k ∣ clockSize l :=
  mul_dvd_mul_left _ (divides b)
theorem cut_down (b : k ≤ l) : cut l ⊆ cut k := power_down _ _ (clock_chain b)
theorem cut_closed (k : ℕ) : IsClosed (cut k) := power_closed _ _ _
theorem aligned_closed : IsClosed alignedStarts := isClosed_iInter cut_closed

theorem rotated_aligned (v : Tag) (g : Hue) :
    (⟨stream (rotated v g),in_tape v g⟩ : Tape) ∈ alignedStarts := by
  apply mem_iInter.mpr
  intro k
  apply mem_closure_iff.mpr
  intro V o b
  obtain ⟨j,h⟩ := Orbit.neighbourhood o b
  obtain ⟨t,_,_,d,_,q,w⟩ := (repeats_hue (dark allGraph) v g (k+j)).late 0
  have a : clockSize k ∣ 5*t := mul_dvd_mul_left _ (dvd_trans (divides (Nat.le_add_right k j)) d)
  refine ⟨nextBit^[5*t] origin,h _ ?_,5*t,a,rfl⟩
  intro i l
  rw [nextBit,Orbit.evaluate]
  change stream (reel (dark allGraph)) (5*t+i) = stream (rotated v g) i
  have s : i < k+j := by omega
  rw [stream_shift _ d q s]
  apply stream_fit _ s
  intro r e
  rw [shift]
  exact w r (e.trans (grows _))

theorem board_aligned : board ⊆ alignedStarts := by
  rintro _ ⟨A,rfl⟩
  have e : (⟨stream (rotated (dark A) 0),in_tape (dark A) 0⟩ : Tape) = beginTape A := by
    apply Subtype.ext
    change stream (rotated (dark A) 0) = stream (reel (dark A))
    rw [show rotated (dark A) 0 = reel (dark A) from funext fun _ => plain _]
  rw [←e]
  exact rotated_aligned _ _

theorem lit_aligned (A : Bank) (s : Word) (z g : Hue) :
    litTape A s z g ∈ alignedStarts := rotated_aligned (lit A s z) (g-z)

theorem lit_reference :
    ∃ v ∈ alignedStarts, v ∈ torch := ⟨_,lit_aligned allGraph (fun _ => false) 0 0,light_on _ _ _ _⟩

end
end Lens

#print axioms Lens.bulb_cont
#print axioms Lens.bulb_on
#print axioms Lens.clock_pos
#print axioms Lens.clock_step
#print axioms Lens.clock_chain
#print axioms Lens.cut_down
#print axioms Lens.cut_closed
#print axioms Lens.aligned_closed
#print axioms Lens.rotated_aligned
#print axioms Lens.board_aligned
#print axioms Lens.lit_aligned
#print axioms Lens.lit_reference
