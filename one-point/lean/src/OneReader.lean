import AllReadings
/-! One unaltered lamp and fixed decoding, with the map, start, target and size all allowed to vary. The open return implication is asserted for clopen targets only. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}

theorem recorded_total [SecondCountableTopology X] (T : P → X → X) (v : P → X) (q : P) :
    ∃ y, (q,y) ∈ recordSets T v := by
  letI : Nonempty X := ⟨v q⟩
  obtain ⟨y,h⟩ := exists_dense_seq X
  refine ⟨y,show Chorus.carries (T q) (v q) (closure (range y)) from ?_⟩
  rw [h.closure_range]
  refine ⟨isClosed_univ,univ_nonempty,fun V _ d => ⟨1,fun i =>
    ⟨i+1,by omega,le_rfl,by omega,d (mem_univ _),fun _ _ => d (mem_univ _)⟩⟩⟩

theorem all_calendars [CompactSpace X] [SecondCountableTopology X]
    (a : labelledLists j u c (recordSets T v)) (h : Continuous c) (e : Surjective c)
    (r : continuousFamily T) (q : P) {D : Set X} (b : IsClopen D) :
    Diary nextBit (u q) (readTarget c D) ∈ central ↔ Diary (T q) (v q) D ∈ central := by
  rw [Chorus.target (at_setting r q) b,Chorus.target continuous_next
    (show IsClopen (readTarget c D) from torch_clopen.inter (b.preimage (decode_cont h)))]
  exact all_targets a h e q D

theorem one_reader [CompactSpace X] [PolishSpace X] [PolishSpace P]
    (f : Continuous j) (w : Injective j) (h : Continuous c) (e : Surjective c)
    (r : continuousFamily T) (a : Continuous v) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board ∧ u q ∈ strip) ∧
      labelledLists j u c (recordSets T v) ∧ ∀ q D,
        (Chorus.found nextBit (u q) (readTarget c D) ↔ Chorus.found (T q) (v q) D) ∧
        (∀ n, finiteTest nextBit (u q) (readTarget c D) n ↔ finiteTest (T q) (v q) D n) ∧
        (IsClopen D →
          (Diary nextBit (u q) (readTarget c D) ∈ central ↔ Diary (T q) (v q) D ∈ central)) := by
  obtain ⟨u,b,t,g⟩ := labelled_lists f w h e (all_recorded r a) (recorded_total T v)
  exact ⟨u,b,distinguish g w e (recorded_total T v),fun q => ⟨t q,on_board (t q)⟩,g,
    fun q D => ⟨all_targets g h e q D,all_bounds g h e q D,all_calendars g h e r q⟩⟩
end
end Lens

#print axioms Lens.recorded_total
#print axioms Lens.all_calendars
#print axioms Lens.one_reader
