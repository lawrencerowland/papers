import CountingUpper
import LampTheorem
/-! One machine, one light and one diary. The colour questions and the finite size questions each attain their independent upper bound. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}
variable {F : ℕ → Set P} {q : P}

theorem state_polish : PolishSpace State := (show IsClosed hull from isClosed_closure).polishSpace

theorem exact_sizes [PolishSpace P] {j : P → Baire} (v : Continuous j) (w : Injective j)
    {D : Set State} (b : insidePanel ⊆ D) (F : ℕ → Set P) :
    requested step lamp D F ↔ controlled F := by
  letI : PolishSpace State := state_polish
  constructor
  · exact must_obey step_cont lamp_clopen.2
  · rintro ⟨u,a⟩
    obtain ⟨f,c,h⟩ := prescribed_sizes v w u a
    exact ⟨f,c,fun x => ⟨b (h x).1,(h x).2.2.2.1⟩⟩

def sizeLaw {X : Type} [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue) (D : Set X) :=
  ∀ (P : Type) [TopologicalSpace P] [PolishSpace P] (j : P → Baire),
    Continuous j → Injective j →
    (∀ D' : Set X, D ⊆ D' → ∀ F : ℕ → Set P, requested T L D' F ↔ controlled F) ∧
    (∀ F : ℕ → Set P, controlled F → ∃ f : P → X, Continuous f ∧ ∀ x,
      f x ∈ D ∧ Chorus.found T (f x) L ∧
      (∀ n, finiteTest T (f x) L n ↔ x ∈ F n) ∧
      ((∀ n, x ∉ F n) → ∀ K ⊆ L, Chorus.carries T (f x) K →
        Surjective (fun y : K => c y.val)))

theorem sizes : sizeLaw step lamp display insidePanel := by
  intro P _ _ j v w
  refine ⟨fun _ b => exact_sizes v w b,fun F a => ?_⟩
  obtain ⟨f,c,h⟩ := prescribed_sizes v w a.1 a.2
  exact ⟨f,c,fun x => ⟨(h x).1,(h x).2.2⟩⟩

theorem shapes (H : Shade → Dates) (d : roomFor H) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (T : X → X) (L : Set X) (c : X → Hue) (D : Set X) (W : Dates),
        ruleFor T L c D H W ∧ sizeLaw T L c D := by
  obtain ⟨t,q⟩ := layout_choice d
  letI : Layout := t
  exact ⟨State,inferInstance,inferInstance,metre,step,lamp,display,insidePanel,calendar,realised q,sizes⟩

theorem two [PolishSpace P] {j : P → Baire} (v : Continuous j) (w : Injective j) {S : Set P} (a : AnalyticSet S) :
    ∃ f : P → State, Continuous f ∧ ∀ x, f x ∈ insidePanel ∧ f x ∈ entire ∧
      finiteTest step (f x) lamp 1 ∧ (finiteTest step (f x) lamp 0 ↔ x ∈ S) := by
  let F := fun n : ℕ => if n = 0 then S else univ
  have h : Monotone F := by
    intro n m b
    by_cases q : m = 0
    · rw [show n = m by omega]
    · simp [F,q]
  have b : ∀ n, AnalyticSet (F n) := by
    intro n
    dsimp only [F]
    split
    · exact a
    · exact isClosed_univ.analyticSet
  obtain ⟨f,c,m⟩ := prescribed_sizes v w h b
  exact ⟨f,c,fun x => ⟨(m x).1,(m x).2.1,((m x).2.2.2.1 1).mpr (mem_univ x),
    (m x).2.2.2.1 0⟩⟩

theorem two_not_borel : ∃ f : Word → State, Continuous f ∧
    (∀ x, f x ∈ entire ∧ finiteTest step (f x) lamp 1) ∧
    ¬MeasurableSet {x | finiteTest step (f x) lamp 0} := by
  obtain ⟨j,v,w⟩ := bit_path
  obtain ⟨f,c,b⟩ := two v w upper
  refine ⟨f,c,fun x => ⟨(b x).2.1,(b x).2.2.1⟩,?_⟩
  rw [show {x | finiteTest step (f x) lamp 0} = DC from Set.ext fun x => (b x).2.2.2]
  exact central_not_borel
end
end Lens

#print axioms Lens.state_polish
#print axioms Lens.exact_sizes
#print axioms Lens.sizes
#print axioms Lens.shapes
#print axioms Lens.two
#print axioms Lens.two_not_borel
