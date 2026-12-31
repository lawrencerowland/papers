import PaletteRule
/-! The classifications coexist on one machine in one dark diary fibre. For general analytic palettes the allowed dates for the empty question alone suffice. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]

theorem all_palettes [PolishSpace P] (v : Continuous j) (w : Injective j) {D : Set State}
    (b : insidePanel ⊆ D) (l : D ⊆ entire) :
    admits step lamp display D S ↔ lawful S := by
  letI : PolishSpace State := state_polish
  constructor
  · rintro ⟨u,c,e,h⟩
    refine palette_forced step_cont lamp_clopen.1 display_cont c (fun q => ?_) h
    apply (Chorus.target step_cont lamp_clopen).mp
    rw [(l (e q)).2]
    exact lit_days
  · intro a
    obtain ⟨u,c,e,h,_⟩ := program_all v w a
    exact ⟨u,c,fun _ => b (e _),h⟩

def paletteLaw [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue) (D : Set X) (W : Dates) :=
  ∀ (P : Type) [TopologicalSpace P] [PolishSpace P] (j : P → Baire),
    Continuous j → Injective j →
    (∀ D' : Set X, D ⊆ D' → D' ⊆ darkFibre T L W →
      ∀ S : Set (P × Album), admits T L c D' S ↔ lawful S) ∧
    (∀ S : Set (P × Album), lawful S →
      ∃ u : P → X, Continuous u ∧ (∀ x, u x ∈ D) ∧ answers T L c u S ∧ sections T L c u S)

theorem palettes : paletteLaw step lamp display insidePanel calendar := by
  intro P _ _ j v w
  exact ⟨fun _ b l _ => all_palettes v w b l,fun _ => program_all v w⟩

theorem combined (H : Shade → Dates) (d : roomFor H) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (T : X → X) (L : Set X) (c : X → Hue) (D : Set X) (W : Dates),
        ruleFor T L c D H W ∧ sizeLaw T L c D ∧ paletteLaw T L c D W := by
  obtain ⟨t,q⟩ := layout_choice d
  letI : Layout := t
  exact ⟨State,inferInstance,inferInstance,metre,step,lamp,display,insidePanel,calendar,
    realised q,sizes,palettes⟩

theorem cantor_palette (S : Set (Word × Album)) :
    admits step lamp display entire S ↔ lawful S := by
  obtain ⟨j,v,w⟩ := bit_path
  exact all_palettes v w part Subset.rfl

theorem baire_palette (S : Set (Baire × Album)) :
    admits step lamp display entire S ↔ lawful S :=
  all_palettes continuous_id injective_id part Subset.rfl

theorem direct (v : Continuous j) (w : Injective j) (a : AnalyticSet S) :
    ∃ u : P → State, Continuous u ∧ (∀ q, u q ∈ insidePanel) ∧
      (∀ q D, available step lamp display (u q) D ↔
        D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D) ∧
      sections step lamp display u S := by
  obtain ⟨C,d,b⟩ := depict v w a
  refine ⟨_,start_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),fun _ => mem_range_self _,
    fun q D => ?_,?_⟩
  · exact (exists_congr fun _ => and_assoc.symm).trans (permitted d b)
  · intro q H e
    obtain ⟨y,r,f⟩ := b.2 _ _ e
    obtain ⟨s,l,t,p⟩ := select_branch r vault
    let A := deposit (Nodes.graph C (j q))
    have g : certified A s vault := ⟨l,by dsimp only [A];rwa [deposited]⟩
    exact ⟨_,home_colour A s (H 0),reads_back _ _ _,range_subset_iff.mpr (bright _ _ _),
      fun _ => extend_palette g (along t p f)⟩
end
end Lens

#print axioms Lens.all_palettes
#print axioms Lens.palettes
#print axioms Lens.combined
#print axioms Lens.cantor_palette
#print axioms Lens.baire_palette
#print axioms Lens.direct
