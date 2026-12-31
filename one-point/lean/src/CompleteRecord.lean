import CostUnchanged
/-! The same open readings can preserve the entire comparison problem while their positive diaries coincide everywhere on the panel and almost surely for preassigned laws. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X : Type} [TopologicalSpace P] [MetricSpace X] {j : P → Baire}
variable {T : P → X → X} {v : P → X} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape}
variable {b : Word}

def allQuestions (b : Word) (X : Type) [MetricSpace X] (c : Hue → X) :=
  Continuous c ∧ Surjective c ∧ Continuous (decoded c) ∧
  (∀ D, closure (retained b c D) = torch ∧ (IsOpen D → IsOpen (retained b c D))) ∧
  (∀ x, x ∉ exceptionalStarts b → ∀ D, Diary nextBit x (retained b c D) = Diary nextBit x torch) ∧
  ∀ (P : Type) [TopologicalSpace P] [PolishSpace P] (j : P → Baire),
  Continuous j → Injective j → ∀ (T : P → X → X) (v : P → X), continuousFamily T → Continuous v →
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board ∧ u q ∈ strip) ∧
      labelledLists (addRow b j) u c (recordSets T v) ∧ ∀ q D,
        Diary nextBit (u q) (retained b c D) = tapeCalendar ∧
        (Chorus.found nextBit (u q) (retained b c D) ↔ Chorus.found (T q) (v q) D) ∧
        (∀ n, finiteTest nextBit (u q) (retained b c D) n ↔ finiteTest (T q) (v q) D n) ∧
        (Chorus.found nextBit (u q) (readTarget c D) ↔ Chorus.found (T q) (v q) D) ∧
        (∀ n, finiteTest nextBit (u q) (readTarget c D) n ↔ finiteTest (T q) (v q) D n) ∧
        (IsClopen D →
          (Diary nextBit (u q) (readTarget c D) ∈ central ↔ Diary (T q) (v q) D ∈ central))

theorem every_question [CompactSpace X] [PolishSpace X] (b : Word)
    (h : Continuous c) (e : Surjective c) : allQuestions b X c := by
  refine ⟨h,e,decode_cont h,fun D => ⟨retained_closure c D b,retained_open h b⟩,
    fun _ p => outside_seal p c,?_⟩
  intro P _ _ j f w T v r a
  obtain ⟨u,l,t,g,s,k⟩ := one_reader (row_cont b f) (row_inj b w) h e r a
  exact ⟨u,l,t,g,s,fun q D =>
    ⟨(outside_seal (outside_board (g q).1 b) c D).trans (g q).2.2,
      retain_sets s h e q D,retain_bounds s h e q D,k q D⟩⟩

def indistinguishable :=
  ∀ (μ : ℕ → Measure Tape) [∀ i, SFinite (μ i)], ∃ b : Word,
    Dense (exceptionalStarts b)ᶜ ∧ (∀ i, μ i (exceptionalStarts b) = 0) ∧
    (∀ x ∈ board, x ∉ exceptionalStarts b) ∧
    (∀ (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X], ∃ c, allQuestions b X c)

theorem universal_record : indistinguishable := by
  intro μ _
  obtain ⟨b,r⟩ := null_tests μ
  refine ⟨b,ordinary_dense b,r,fun _ a => outside_board a b,?_⟩
  intro X _ _ _
  obtain ⟨c,h,e⟩ := maps_onto X
  exact ⟨c,every_question b h e⟩

theorem complete_record (H : Shade → Dates) (s : roomFor H) :
    ∃ τ : Layout, @together τ H ∧ @indistinguishable τ := by
  obtain ⟨τ,w⟩ := universal_tape H s
  exact ⟨τ,w,@universal_record τ⟩
end
end Lens

#print axioms Lens.every_question
#print axioms Lens.universal_record
#print axioms Lens.complete_record
