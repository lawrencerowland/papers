import Between
/-! One additional fixed bit selects a clopen part of the lamp. Use the remaining coordinates to report a point in a compact space. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {j : P → Baire}
variable {R : Set (P × (ℕ → X))} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape} {K : Set Tape} {V : Set Hue} {y : ℕ → X}

def frameZero (x : Hue) : Hue
  | 0 => 0
  | n+1 => x n

def dropZero (x : Hue) : Hue := fun n => x (n+1)

theorem frame_cont : Continuous frameZero := by
  apply continuous_pi
  rintro (_|n)
  · exact continuous_const
  · exact continuous_apply n

theorem drop_cont : Continuous dropZero := continuous_pi fun n => continuous_apply (n+1)
theorem unframe (x : Hue) : dropZero (frameZero x) = x := rfl

def lowerHalf : Shade := {x | x 0 = 0}
def halfLight := screened lowerHalf
def outputOf (c : Hue → X) (y : Tape) := c (dropZero (screen y))
def allowHalf (x : Tape) (K : Set Tape) := K ⊆ halfLight ∧ Chorus.carries nextBit x K

theorem lower_proper : lowerHalf ≠ univ := by
  intro h
  have b : (fun _ => 1 : Hue) ∈ lowerHalf := by rw [h];exact mem_univ _
  exact one_ne_zero b

theorem lower_clopen : IsClopen lowerHalf := by
  exact ⟨(isClosed_discrete ({0} : Set Digit)).preimage (show Continuous (fun x : Hue => x 0) from continuous_apply 0),
    (isOpen_discrete ({0} : Set Digit)).preimage (show Continuous (fun x : Hue => x 0) from continuous_apply 0)⟩

theorem half_clopen : IsClopen halfLight := torch_clopen.inter (lower_clopen.preimage screen_cont)

theorem half_bit (x : Tape) :
    x ∈ halfLight ↔ x.val 0 = true ∧ x.val 1 = true ∧ x.val 8 = false := by
  have h : p 0 = 1 := rfl
  change x ∈ torch ∧ screen x 0 = 0 ↔ _
  rw [two_bits,screen,h]
  cases x.val (5*1+3) <;> simp [printBit,and_assoc]

theorem output_cont (h : Continuous c) : Continuous (outputOf c) :=
  h.comp (drop_cont.comp screen_cont)

def tagRows (p : P × Album) : P × Album := (p.1,frameZero ∘ p.2)
def proposal (c : Hue → X) (p : P × Album) : P × (ℕ → X) := (p.1,c ∘ p.2)
def translated (R : Set (P × (ℕ → X))) (c : Hue → X) :=
  tagRows '' (proposal c ⁻¹' R)

theorem proposal_cont (h : Continuous c) : Continuous (proposal (P:=P) c) :=
  continuous_fst.prod_mk (continuous_pi fun i => h.comp ((continuous_apply i).comp continuous_snd))

theorem translated_analytic [PolishSpace P] [T2Space X] (a : AnalyticSet R) (h : Continuous c) :
    AnalyticSet (translated R c) :=
  (a.preimage (proposal_cont h)).image_of_continuous (proposal_cont frame_cont)
end
end Lens

#print axioms Lens.frame_cont
#print axioms Lens.drop_cont
#print axioms Lens.unframe
#print axioms Lens.lower_proper
#print axioms Lens.lower_clopen
#print axioms Lens.half_clopen
#print axioms Lens.half_bit
#print axioms Lens.output_cont
#print axioms Lens.proposal_cont
#print axioms Lens.translated_analytic
