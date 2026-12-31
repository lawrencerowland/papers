import CostAttained
/-! Exact joint classification, including the identical-diary alternative and all tests between the ordinary and enlarged ones. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}
variable [Layout] {f : Hue → X × Hue} {u : P → Tape} {b : Word} {K : Set Tape}

theorem loose_inclusion (b : Word) (f : Hue → X × Hue) (D : Set X) :
    colourTest torch (readValue f) D ⊆ lenient b f D := fun _ d => ⟨d.1,Or.inr d.2⟩

theorem complete_table [PolishSpace P] [PolishSpace X] [CompactSpace X] [Nonempty X]
    (v : Continuous j) (w : Injective j) (h : Continuous f) (e : Surjective f)
    (b : Word) (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) :
    (∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      ∀ O, betweenTests b f O → asksTogether nextBit u O S F) ↔ jointLaw S F := by
  constructor
  · rintro ⟨g,t,_,l,d⟩
    letI : PolishSpace Tape := tape_polish
    exact bound_joint continuous_next torch_clopen (continuous_fst.comp (decode_cont h)) t
      (fun q => full_lamp (on_board (l q)))
      (d _ (fun _ => ⟨Subset.rfl,loose_inclusion _ _ _⟩))
  · intro r
    obtain ⟨g,t,l,z⟩ := labelled_lists (row_cont b v) (row_inj b w) h e
      (priced_analytic r) (priced_total r)
    exact ⟨g,t,distinguish z (row_inj b w) e (priced_total r),l,fun _ => all_prices h e r z⟩

theorem ordinary_table [PolishSpace P] [PolishSpace X] [CompactSpace X] [Nonempty X]
    (v : Continuous j) (w : Injective j) (h : Continuous f) (e : Surjective f)
    (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) :
    (∃ u : P → Tape, Continuous u ∧ (∀ q, u q ∈ strip) ∧
      asksTogether nextBit u (colourTest torch (readValue f)) S F) ↔ jointLaw S F := by
  constructor
  · rintro ⟨g,t,l,d⟩
    letI : PolishSpace Tape := tape_polish
    exact bound_joint continuous_next torch_clopen (continuous_fst.comp (decode_cont h)) t
      (fun q => full_lamp (l q)) d
  · intro r
    obtain ⟨g,t,_,l,z⟩ := (complete_table v w h e (fun _ => false) S F).mpr r
    exact ⟨g,t,fun q => on_board (l q),z _ (fun _ => ⟨Subset.rfl,loose_inclusion _ _ _⟩)⟩

theorem loose_agreement {x : Tape} (a : x ∉ exceptionalStarts b) (f : Hue → X × Hue) (D : Set X) :
    Diary nextBit x (lenient b f D) = Diary nextBit x torch :=
  outside_seal a (Prod.fst ∘ f) D

theorem loose_topology (h : Continuous f) (b : Word) (D : Set X) :
    closure (lenient b f D) = torch ∧ (IsOpen D → IsOpen (lenient b f D)) :=
  by
    have g : Continuous (readValue f) := continuous_fst.comp (decode_cont h)
    refine ⟨retained_closure (Prod.fst ∘ f) D b,fun d => ?_⟩
    exact torch_clopen.2.inter ((sealed_closed b).isOpen_compl.union (d.preimage g))

theorem joint_readout (X : Type) [TopologicalSpace X] [PolishSpace X] [CompactSpace X] [Nonempty X] :
    ∃ f : Hue → X × Hue, Continuous f ∧ Surjective f ∧ Continuous (readValue f) := by
  letI : MetricSpace (X × Hue) := metrizableSpaceMetric _
  obtain ⟨f,h,e⟩ := maps_onto (X × Hue)
  exact ⟨f,h,e,continuous_fst.comp (decode_cont h)⟩
end
end Lens

#print axioms Lens.loose_inclusion
#print axioms Lens.complete_table
#print axioms Lens.ordinary_table
#print axioms Lens.loose_agreement
#print axioms Lens.loose_topology
#print axioms Lens.joint_readout
