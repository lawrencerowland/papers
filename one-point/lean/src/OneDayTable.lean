import OneDayTransfer
/-! The joint classification on names persists with only one possible exceptional day. Every intermediate enlargement works at the same time. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}
variable [Layout] {f : Hue → X × Hue} {u : P → Tape} {b : Word} {K : Set Tape}

def intermediateQuestions (b : Word) (f : Hue → X × Hue) (O : Set X → Set Tape) :=
  ∀ D, colourTest torch (readValue f) D ⊆ O D ∧ O D ⊆ occasional b (readValue f) D

theorem momentary [PolishSpace P] [PolishSpace X] [CompactSpace X] [Nonempty X]
    (v : Continuous j) (w : Injective j) (h : Continuous f) (e : Surjective f)
    (b : Word) (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) :
    (∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      ∀ O, intermediateQuestions b f O → asksTogether nextBit u O S F) ↔ jointLaw S F := by
  rw [←complete_table v w h e b]
  constructor
  · rintro ⟨u,c,d,l,p⟩
    refine ⟨u,c,d,l,fun O r => p O (fun D => ⟨(r D).1,?_⟩)⟩
    rw [occasional_alt]
    exact (r D).2.trans (subset_union_left _ _)
  · rintro ⟨u,c,d,l,p⟩
    refine ⟨u,c,d,l,fun O r => ?_⟩
    let R := fun D => O D ∩ lenient b f D
    have a : betweenTests b f R := fun D =>
      ⟨subset_inter (r D).1 (loose_inclusion b f D),inter_subset_right _ _⟩
    have z := p R a
    intro q y
    let D := spread y
    have k : identicalMarks (u q) (O D) (R D) := by
      apply cut_agreement (board_aligned (l q))
      intro x g
      have t := (r D).2
      rw [occasional_alt] at t
      exact ⟨fun b => ⟨b,(t b).resolve_right fun s => s.2 g⟩,And.left⟩
    exact ⟨k.1.trans (z q y).1,fun n => (k.2.1 n).trans ((z q y).2 n)⟩

theorem days_only_table [PolishSpace P] [PolishSpace X] [CompactSpace X] [Nonempty X]
    (v : Continuous j) (w : Injective j) (h : Continuous f) (e : Surjective f)
    (b : Word) (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) (a : jointLaw S F) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      asksTogether nextBit u (occasional b (readValue f)) S F ∧
      ∀ x ∈ strip, ∀ D, Diary nextBit x (occasional b (readValue f) D) = tapeCalendar := by
  obtain ⟨u,c,d,l,p⟩ := (momentary v w h e b S F).mpr a
  exact ⟨u,c,d,l,p _ (fun _ => ⟨fun _ t => ⟨t.1,Or.inr t.2⟩,Subset.rfl⟩),
    fun _ t D => (away_diary ((exception_small b).2.2.2 _ t) _ D).trans t.2⟩
end
end Lens

#print axioms Lens.momentary
#print axioms Lens.days_only_table
