import SameOpenDiary
/-! A reserved row of the input records any chosen sequence. Different rows put the exceptional sets in disjoint closed pieces. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}
variable {b : Word}

def addRow (b : Word) (j : P → Baire) (x : P) : Baire :=
  fun n => if n%2=0 then (if b (n/2) then 0 else 1) else j x (n/2)

theorem row_cont (b : Word) (h : Continuous j) : Continuous (addRow b j) := by
  refine continuous_pi fun i => ?_
  by_cases d : i%2=0
  · simp only [addRow,if_pos d];exact continuous_const
  · simp only [addRow,if_neg d];exact (continuous_apply _).comp h

theorem row_inj (b : Word) (h : Injective j) : Injective (addRow b j) := by
  intro x y d
  apply h
  funext n
  have r := congrFun d (2*n+1)
  simpa only [addRow,if_neg (show ¬(2*n+1)%2=0 by omega),
    show (2*n+1)/2=n by omega] using r

def rowID (y : Tape) : Word :=
  fun n => decide (identityOf y (Nat.pair (2*n) 0) = 1)

theorem rowID_cont : Continuous rowID :=
  continuous_pi fun _ => (show Continuous (fun d : Digit => decide (d=1)) from
    continuous_of_discreteTopology).comp ((continuous_apply _).comp (left_cont.comp screen_cont))

theorem labelled_row {y : Tape} (d : identityOf y = graphOf (addRow b j q)) : rowID y = b := by
  funext n
  rw [rowID,d]
  simp only [graphOf,Nat.unpair_pair,addRow,if_pos (show 2*n%2=0 by omega),
    show 2*n/2=n by omega]
  cases b n <;> decide

def sealedPart (b : Word) := {y ∈ torch | screen y ∈ hiddenColours ∧ rowID y = b}
def exceptionalStarts (b : Word) := ⋃ n : ℕ, nextBit^[n] ⁻¹' sealedPart b
def retained (b : Word) (c : Hue → X) (D : Set X) :=
  torch ∩ ((sealedPart b)ᶜ ∪ decoded c ⁻¹' D)

theorem sealed_closed (b : Word) : IsClosed (sealedPart b) :=
  torch_clopen.1.inter ((hidden_closed.preimage screen_cont).inter (isClosed_eq rowID_cont continuous_const))

theorem outside_seal {x : Tape} (h : x ∉ exceptionalStarts b)
    (c : Hue → X) (D : Set X) :
    Diary nextBit x (retained b c D) = Diary nextBit x torch := by
  refine Set.ext fun n => ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,Or.inl ?_⟩⟩
  exact fun d => h (mem_iUnion.mpr ⟨n,d⟩)

theorem outside_board {x : Tape} (e : x ∈ board) (b : Word) : x ∉ exceptionalStarts b := by
  intro d
  obtain ⟨t,h⟩ := mem_iUnion.mp d
  change nextBit^[t] x ∈ sealedPart b at h
  by_cases l : t=0
  · subst t;exact (on_board e).1 h.1
  · exact never_seen e (Nat.pos_of_ne_zero l) h.1 h.2.1
end
end Lens

#print axioms Lens.row_cont
#print axioms Lens.row_inj
#print axioms Lens.rowID_cont
#print axioms Lens.labelled_row
#print axioms Lens.sealed_closed
#print axioms Lens.outside_seal
#print axioms Lens.outside_board
