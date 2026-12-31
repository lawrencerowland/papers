import ListBorel
/-! Program all compact palettes at once. Every permitted palette comes with a continuous section that works simultaneously for all larger compact palettes. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]

def lawful (S : Set (P × Album)) :=
  AnalyticSet S ∧ (∀ u H, spanOf H = univ → (u,H) ∈ S) ∧
    ∀ u H J, spanOf H ⊆ spanOf J → (u,H) ∈ S → (u,J) ∈ S

def answers [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue)
    (u : P → X) (S : Set (P × Album)) :=
  ∀ q H, available T L c (u q) (spanOf H) ↔ (q,H) ∈ S

def admits [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue)
    (D : Set X) (S : Set (P × Album)) :=
  ∃ u : P → X, Continuous u ∧ (∀ q, u q ∈ D) ∧ answers T L c u S

def sections [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue)
    (u : P → X) (S : Set (P × Album)) :=
  ∀ q H, (q,H) ∈ S → ∃ f : Hue → X, Continuous f ∧ LeftInverse c f ∧ range f ⊆ L ∧
    ∀ V, IsClosed V → spanOf H ⊆ V → Chorus.carries T (u q) (f '' V)

theorem palette_forced [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [PolishSpace P]
    {T : X → X} {L : Set X} {c : X → Hue} {u : P → X}
    (t : Continuous T) (l : IsClosed L) (b : Continuous c) (v : Continuous u)
    (a : ∀ q, Chorus.found T (u q) L) (e : answers T L c u S) : lawful S := by
  letI : MetricSpace X := metrizableSpaceMetric X
  refine ⟨?_,?_,?_⟩
  · have d : S = {p : P × Album | available T L c (u p.1) (spanOf p.2)} :=
      Set.ext fun p => (e _ _).symm
    rw [d]
    exact analytic_lists t l b v
  · intro q H p
    obtain ⟨K,h,w⟩ := a q
    exact (e _ _).mp ⟨K,h,w,by rw [p];exact subset_univ _⟩
  · intro q H J d h
    obtain ⟨K,b,w,f⟩ := (e _ _).mpr h
    exact (e _ _).mp ⟨K,b,w,f.trans d⟩

theorem extend_palette {A : Bank} {s : Word} (w : certified A s vault)
    (h : describes s H) (d : IsClosed D) (p : spanOf H ⊆ D) :
    Chorus.carries step (start A) (friend A s (H 0) '' D) := by
  apply carry_palette w (p (begins H 0)) d.isCompact
  intro k
  obtain ⟨m,t⟩ := varying_row h k
  refine ⟨m,fun l b => ?_⟩
  by_cases a : issue l = vault
  · obtain ⟨i,r⟩ := t l b
    exact ⟨_,p (begins H i),by rw [vault_signal w.1 a,sub_sub_cancel,r]⟩
  · exact ⟨_,p (begins H 0),by rw [quiet w.1 a,sub_zero]⟩

theorem realises_palette {C : ClosedInput} (a : IsClosed C) (b : depicts C j S) (h : lawful S) :
    let u := fun x => start (deposit (Nodes.graph C (j x)))
    answers step lamp display u S ∧ sections step lamp display u S := by
  dsimp only
  constructor
  · intro q H
    have e : available step lamp display (start (deposit (Nodes.graph C (j q)))) (spanOf H) ↔
        holds (deposit (Nodes.graph C (j q))) (spanOf H) := by
      exact exists_congr fun _ => and_assoc.symm
    rw [e,permitted a b]
    exact ⟨fun v => v.elim (h.2.1 q H) (by rintro ⟨J,r,d⟩;exact h.2.2 q J H d r),
      fun v => Or.inr ⟨H,v,Subset.rfl⟩⟩
  · intro q H e
    obtain ⟨y,r,f⟩ := b.2 _ _ e
    obtain ⟨s,d,w,p⟩ := select_branch r vault
    let A := deposit (Nodes.graph C (j q))
    have g : certified A s vault := ⟨d,by dsimp only [A];rwa [deposited]⟩
    exact ⟨_,home_colour A s (H 0),reads_back _ _ _,range_subset_iff.mpr (bright _ _ _),
      fun _ => extend_palette g (along w p f)⟩

theorem program_all (v : Continuous j) (w : Injective j) (h : lawful S) :
    ∃ u : P → State, Continuous u ∧ (∀ x, u x ∈ insidePanel) ∧
      answers step lamp display u S ∧ sections step lamp display u S := by
  obtain ⟨C,d,b⟩ := depict v w h.1
  exact ⟨_,start_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),
    fun _ => mem_range_self _,realises_palette d b h⟩
end
end Lens

#print axioms Lens.palette_forced
#print axioms Lens.extend_palette
#print axioms Lens.realises_palette
#print axioms Lens.program_all
