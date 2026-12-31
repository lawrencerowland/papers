import FineTags
/-! A common exceptional set can be made null for any countable list of laws on the starting position, each chosen before the tests. It is also meagre. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}
variable {b : Word}

theorem beyond_countable {D : Set Word} (h : D.Countable) : ∃ b, b ∉ D := by
  by_cases q : D.Nonempty
  · obtain ⟨f,rfl⟩ := h.exists_eq_range q
    refine ⟨fun n => !(f n n),?_⟩
    rintro ⟨n,r⟩
    have a := congrFun r n
    change f n n = !(f n n) at a
    cases v : f n n <;> simp [v] at a
  · exact ⟨fun _ => false,fun d => q ⟨_,d⟩⟩

theorem positive_rows (μ : Measure Tape) [SFinite μ] (t : ℕ) :
    {b : Word | 0 < μ (nextBit^[t] ⁻¹' sealedPart b)}.Countable := by
  refine Measure.countable_meas_pos_of_disjoint_iUnion
    (fun b => ((sealed_closed b).preimage (continuous_next.iterate t)).measurableSet) ?_
  intro a b d
  apply Set.disjoint_left.mpr
  intro y l h
  exact d (l.2.2.symm.trans h.2.2)

theorem null_tests (μ : ℕ → Measure Tape) [∀ i, SFinite (μ i)] :
    ∃ b : Word, ∀ i, μ i (exceptionalStarts b) = 0 := by
  have c := countable_iUnion fun i => countable_iUnion fun t => positive_rows (μ i) t
  obtain ⟨b,h⟩ := beyond_countable c
  refine ⟨b,fun i => measure_iUnion_null fun t => ?_⟩
  exact le_antisymm (le_of_not_gt fun d => h (mem_iUnion₂.mpr ⟨i,t,d⟩)) (zero_le _)

theorem ordinary_dense (b : Word) : Dense (exceptionalStarts b)ᶜ := by
  intro y
  apply _root_.mem_closure_iff.mpr
  intro V o a
  obtain ⟨t,_,h⟩ := tape_minimal (beginTape allGraph) V o ⟨y,a⟩
  refine ⟨_,h,?_⟩
  intro p
  obtain ⟨n,e⟩ := mem_iUnion.mp p
  apply outside_board (mem_range_self allGraph) b
  exact mem_iUnion.mpr ⟨n+t,by rw [iterate_add];exact e⟩

theorem plain_intersection (b : Word) :
    (exceptionalStarts b)ᶜ = ⋂ n : ℕ, (nextBit^[n] ⁻¹' sealedPart b)ᶜ :=
  compl_iUnion _
end
end Lens

#print axioms Lens.beyond_countable
#print axioms Lens.positive_rows
#print axioms Lens.null_tests
#print axioms Lens.ordinary_dense
#print axioms Lens.plain_intersection
