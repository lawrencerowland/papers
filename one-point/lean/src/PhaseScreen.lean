import AllMinimal
import SelectedTests
import ClockBands
/-! Read digit i at the next phase-zero position of level i+1, even when the present position is between two cuts. -/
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

theorem cut_hit (i : ℕ) (y : Tape) : ∃ t : ℕ, nextBit^[t] y ∈ cut i := by
  obtain ⟨t,_,b⟩ := tape_minimal y _ (exact_cut i).2 ⟨origin,power_start _ _ _⟩
  exact ⟨t,b⟩

def atCut (i : ℕ) (y : Tape) := Nat.find (cut_hit i y)

theorem when_cut (i t : ℕ) (y : Tape) : atCut i y = t ↔
    nextBit^[t] y ∈ cut i ∧ ∀ j < t, nextBit^[j] y ∉ cut i :=
  Nat.find_eq_iff (cut_hit i y)

theorem waiting_open (i t : ℕ) : IsOpen {y | atCut i y = t} := by
  have e : {y | atCut i y = t} = (nextBit^[t] ⁻¹' cut i) ∩
      ⋂ j ∈ Finset.range t, (nextBit^[j] ⁻¹' cut i)ᶜ := by
    ext y
    simp only [mem_setOf_eq,when_cut,mem_inter_iff,mem_iInter,Finset.mem_range,mem_compl_iff,
      mem_preimage]
  rw [e]
  exact ((exact_cut i).2.preimage (continuous_next.iterate t)).inter
    (isOpen_biInter_finset fun j _ =>
      ((exact_cut i).1.preimage (continuous_next.iterate j)).isOpen_compl)

def restartAt (i : ℕ) (y : Tape) := nextBit^[atCut i y] y

theorem restart_cont (i : ℕ) : Continuous (restartAt i) := by
  rw [continuous_def]
  intro V o
  have e : restartAt i ⁻¹' V = ⋃ t : ℕ, {y | atCut i y = t} ∩ (nextBit^[t] ⁻¹' V) := by
    ext y
    constructor
    · exact fun h => mem_iUnion.mpr ⟨_,rfl,h⟩
    intro h
    obtain ⟨t,b,g⟩ := mem_iUnion.mp h
    change atCut i y = t at b
    simpa only [mem_preimage,restartAt,b] using g
  rw [e]
  exact isOpen_iUnion fun t => (waiting_open i t).inter (o.preimage (continuous_next.iterate t))

def phaseScreen (y : Tape) : Hue := fun i => screen (restartAt (i+1) y) i

theorem phase_cont : Continuous phaseScreen :=
  continuous_pi fun i => (continuous_apply _).comp (screen_cont.comp (restart_cont (i+1)))

theorem phase_now (h : y₁ ∈ alignedStarts) : phaseScreen y₁ = screen y₁ := by
  funext i
  have e : atCut (i+1) y₁ = 0 := (when_cut _ _ _).mpr
    ⟨mem_iInter.mp h _,fun j b => (Nat.not_lt_zero j b).elim⟩
  rw [phaseScreen,restartAt,e,iterate_zero_apply]

theorem aligned_wait (h : y₁ ∈ alignedStarts) (v : x₁ ∈ alignedStarts) (i t : ℕ) :
    atCut i (nextBit^[t] y₁) = atCut i (nextBit^[t] x₁) := by
  have q (j) : nextBit^[j] (nextBit^[t] y₁) ∈ cut i ↔ nextBit^[j] (nextBit^[t] x₁) ∈ cut i := by
    rw [← iterate_add_apply,← iterate_add_apply,read_cut h,read_cut v]
  rw [when_cut]
  obtain ⟨l,r⟩ := (when_cut _ _ (nextBit^[t] x₁)).mp rfl
  exact ⟨(q _).mpr l,fun j b u => r j b ((q _).mp u)⟩
end
end Lens

#print axioms Lens.cut_hit
#print axioms Lens.when_cut
#print axioms Lens.waiting_open
#print axioms Lens.restart_cont
#print axioms Lens.phase_cont
#print axioms Lens.phase_now
#print axioms Lens.aligned_wait
