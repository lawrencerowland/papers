import RegisterClosure
/-! A common proximal extension for any collection of open questions. One forward register per question suffices. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {ι X : Type} [TopologicalSpace X] {T : X → X}
variable {D : ι → Set X} {x : X}
variable {Y : Type} [TopologicalSpace Y] {S : Y → Y} {f : Y → X} {V : ι → Set Y}
variable {Z : Set (Monitored ι X)}

structure completeReadings (S : Y → Y) (T : X → X) (f : Y → X) (V : ι → Set Y)
    (D : ι → Set X) : Prop where
  cont : Continuous S
  minimal : Minimal S
  projection : Continuous f
  onto : Surjective f
  respects : Semiconj f S T
  fibres : proximalFibres S f
  codes : ∀ i, resolvesOpen f (D i) (V i)

def baseOf (Z : Set (Monitored ι X)) (y : Z) := y.val.1
def keepBit (Z : Set (Monitored ι X)) (i : ι) : Set Z := Subtype.val ⁻¹' positiveBit X i

theorem keep_separates (w : MapsTo (followAll ι T) Z Z) :
    separatesFibre (restrict w) (baseOf Z) (keepBit Z) := by
  intro y z f h
  apply Subtype.ext
  refine Prod.ext f (funext fun i => funext fun n => ?_)
  have r (v : Z) : (restrict w)^[n] v ∈ keepBit Z i ↔ v.val.2 i n = true := by
    rw [keepBit,mem_preimage,(subtype_map w).iterate_right]
    exact (congrArg (· = true) (all_bits (T:=T) v.val n i)).to_iff
  have b := (r y).symm.trans ((h i n).trans (r z))
  exact Bool.eq_iff_iff.mpr b

theorem keep_codes (s : Z ⊆ allLimits T D) (i : ι) (o : IsOpen (D i)) :
    resolvesOpen (baseOf Z) (D i) (keepBit Z i) := by
  rw [keepBit]
  exact ⟨(positive_clopen X i).preimage continuous_subtype_val,
    fun y b => read_is_true (s y.property) i o b,
    fun y b => read_in_closure (s y.property) i b⟩

theorem single_display [CompactSpace X] [T2Space X] [Nonempty X]
    (c : Continuous T) (m : Minimal T) (o : ∀ i, IsOpen (D i)) :
    ∃ Z : Set (Monitored ι X), IsClosed Z ∧
      ∃ S : Z → Z, completeReadings S T (baseOf Z) (keepBit Z) D := by
  have b : (allLimits T D).Nonempty :=
    ⟨_,subset_closure (mem_range_self (f:=enterAll T D) (Classical.arbitrary X))⟩
  obtain ⟨Z,s,h,⟨z,e⟩,w,g⟩ := minimal_part (continuous_all ι c) isClosed_closure
    (all_invariant c D) b
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp h.isCompact
  have t := restrict_cont w (continuous_all ι c)
  have a : Continuous (baseOf Z) := continuous_subtype_val.fst
  have u : Semiconj (baseOf Z) (restrict w) T := fun _ => rfl
  have r i := keep_codes s i (o i)
  refine ⟨Z,h,_,t,g,a,?_,u,generated_proximal t c m a u o r (keep_separates w),r⟩
  intro x
  obtain ⟨p,_,j⟩ := envelope_forward m a u ⟨z,e⟩ x
  exact ⟨_,j⟩
end
end Lens

#print axioms Lens.keep_separates
#print axioms Lens.keep_codes
#print axioms Lens.single_display
