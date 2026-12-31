import PartialPrices
/-! The same joint law is necessary and sufficient even when only the exceptional-day family is tested. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}
variable [Layout] {f : Hue → X × Hue} {u : P → Tape} {b : Word} {K : Set Tape}

theorem exact_survey [PolishSpace P] [PolishSpace X] [CompactSpace X] [Nonempty X]
    (v : Continuous j) (w : Injective j) (h : Continuous f) (e : Surjective f)
    (b : Word) (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) :
    (∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      asksTogether nextBit u (occasional b (readValue f)) S F) ↔ jointLaw S F := by
  constructor
  · rintro ⟨u,d,_,l,a⟩
    letI : MetricSpace X := metrizableSpaceMetric X
    letI : PolishSpace Tape := tape_polish
    letI : MetricSpace Tape := metrizableSpaceMetric Tape
    exact bound_partial continuous_next torch_clopen (patch_closed b)
      (continuous_fst.comp (decode_cont h)) d (fun q => full_lamp (on_board (l q))) a
  · intro a
    obtain ⟨u,l,g,d,k,_⟩ := days_only_table v w h e b S F a
    exact ⟨u,l,g,d,k⟩

theorem all_inputs [PolishSpace X] [CompactSpace X] [Nonempty X]
    (e : Surjective f) (b : Word) : SurjOn (readValue f) (exceptionPatch b) univ := by
  intro x _
  obtain ⟨y,w,v⟩ := patch_onto b e (mem_univ (x,(0 : Hue)))
  exact ⟨y,w,congrArg Prod.fst v⟩
end
end Lens

#print axioms Lens.exact_survey
#print axioms Lens.all_inputs
