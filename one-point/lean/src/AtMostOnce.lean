import BackwardStarts
import Mathlib.Dynamics.Ergodic.MeasurePreserving
/-! Change an arbitrary subtarget on the common cut only. One exceptional date per orbit works for the entire family at once. The exceptional starts form a null set for every invariant finite law. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y z : Tape} {U V K : Set Tape} {t n m : ℕ} {b : Word}
variable {X : Type} {D E : Set X} {f : Tape → X}

def meetsCut := ⋃ t : ℕ, nextBit^[t] ⁻¹' alignedStarts
def withLamp (U : Set Tape) := U ∪ (torch \ alignedStarts)

theorem cut_measurable : MeasurableSet meetsCut :=
  MeasurableSet.iUnion fun n => (aligned_closed.preimage (continuous_next.iterate n)).measurableSet

theorem cut_ordinary : Dense (meetsCut)ᶜ ∧ IsGδ (meetsCut)ᶜ := by
  constructor
  · intro x
    apply mem_closure_iff.mpr
    intro V o a
    obtain ⟨t,h,b⟩ := tape_minimal origin _ o ⟨x,a⟩
    refine ⟨_,b,fun p => ?_⟩
    obtain ⟨n,d⟩ := mem_iUnion.mp p
    have e : nextBit^[n+t] origin ∈ alignedStarts := by
      rw [iterate_add_apply];exact d
    exact cut_transverse (board_aligned (mem_range_self allGraph)) _ (by omega) e
  · rw [meetsCut,compl_iUnion]
    exact IsGδ.iInter fun i => (aligned_closed.preimage
      (continuous_next.iterate i)).isOpen_compl.isGδ

theorem invariant_null (μ : Measure Tape) [IsFiniteMeasure μ] (m : MeasurePreserving nextBit μ μ) :
    μ meetsCut = 0 := by
  have d : Pairwise (Disjoint on fun t : ℕ => nextBit^[t] ⁻¹' alignedStarts) := by
    intro i j e
    exact Set.disjoint_left.mpr fun x b c => e (one_date x b c)
  rw [meetsCut,measure_iUnion d fun i =>
    (aligned_closed.preimage (continuous_next.iterate i)).measurableSet]
  simp_rw [fun t => (m.iterate t).measure_preimage aligned_closed.measurableSet]
  by_cases w : μ alignedStarts = 0
  · simp [w]
  · have h := measure_ne_top μ meetsCut
    rw [meetsCut,measure_iUnion d fun i =>
      (aligned_closed.preimage (continuous_next.iterate i)).measurableSet] at h
    simp_rw [fun t => (m.iterate t).measure_preimage aligned_closed.measurableSet] at h
    exact (h (ENNReal.tsum_const_eq_top_of_ne_zero w)).elim

theorem free_dense : closure (torch \ alignedStarts) = torch := by
  refine Subset.antisymm (closure_minimal (diff_subset _ _) torch_clopen.1)
    (fun x v => mem_closure_iff.mpr fun W o b => ?_)
  obtain ⟨y,⟨l,g⟩,d⟩ := cut_ordinary.1.inter_open_nonempty _ (o.inter torch_clopen.2)
    ⟨x,b,v⟩
  exact ⟨y,l,g,fun e => d (mem_iUnion.mpr ⟨0,e⟩)⟩

theorem lamp_marks (b : x ∈ alignedStarts) (U V : Set Tape) :
    identicalMarks x (withLamp U ∩ V) (U ∩ V) := by
  apply cut_agreement b
  intro y h
  simp [withLamp,h]

theorem lamp_topology (h : U ⊆ torch) :
    closure (withLamp U) = torch ∧ (IsOpen U → IsOpen (withLamp U)) := by
  refine ⟨Subset.antisymm (closure_minimal (union_subset h (diff_subset _ _)) torch_clopen.1)
    (free_dense ▸ closure_mono (subset_union_right U (torch \ alignedStarts))),?_⟩
  exact fun o => o.union (torch_clopen.2.inter aligned_closed.isOpen_compl)

theorem lamp_agrees (h : U ⊆ torch) (b : x ∉ alignedStarts) :
    x ∈ withLamp U ↔ x ∈ torch :=
  ⟨fun a => a.elim (fun e => h e) And.left,fun a => Or.inr ⟨a,b⟩⟩

theorem lamp_diary (b : x ∈ alignedStarts) (h : U ⊆ torch) :
    Diary nextBit x (withLamp U) = Diary nextBit x torch := by
  ext i
  exact and_congr_right fun v => lamp_agrees h (cut_transverse b i v)

theorem single_date (x : Tape) :
    {n : ℕ | ∃ U ⊆ torch, ¬(nextBit^[n] x ∈ withLamp U ↔ nextBit^[n] x ∈ torch)}.Subsingleton := by
  rintro n ⟨U,h,e⟩ m ⟨V,l,d⟩
  exact one_date x (show nextBit^[n] x ∈ alignedStarts from by_contra fun b => e (lamp_agrees h b))
    (show nextBit^[m] x ∈ alignedStarts from by_contra fun b => d (lamp_agrees l b))
end
end Lens

#print axioms Lens.cut_measurable
#print axioms Lens.cut_ordinary
#print axioms Lens.invariant_null
#print axioms Lens.free_dense
#print axioms Lens.lamp_marks
#print axioms Lens.lamp_topology
#print axioms Lens.lamp_agrees
#print axioms Lens.lamp_diary
#print axioms Lens.single_date
