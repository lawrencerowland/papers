import TapeSizes
/-! On this fixed binary tape it can be non-Borel to decide if one point suffices even when two always suffice. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}
variable {F : ℕ → Set P} {E : Shade → Set P}

theorem tape_exact [PolishSpace P] {j : P → Baire} (v : Continuous j) (w : Injective j)
    {D : Set Tape} (b : board ⊆ D) (F : ℕ → Set P) :
    requested nextBit torch D F ↔ controlled F := by
  letI : PolishSpace Tape := tape_polish
  constructor
  · exact must_obey continuous_next torch_clopen.2
  · rintro ⟨u,a⟩
    obtain ⟨f,c,h⟩ := tape_sizes v w u a
    exact ⟨f,c,fun x => ⟨b (h x).1,(h x).2.2.2.1⟩⟩

theorem all_tape_sizes : sizeLaw nextBit torch screen board := by
  intro P _ _ j v w
  refine ⟨fun _ b => tape_exact v w b,fun F a => ?_⟩
  obtain ⟨f,c,h⟩ := tape_sizes v w a.1 a.2
  exact ⟨f,c,fun x => ⟨(h x).1,(h x).2.2⟩⟩

theorem two_tape [PolishSpace P] {j : P → Baire} (v : Continuous j) (w : Injective j) {S : Set P} (a : AnalyticSet S) :
    ∃ f : P → Tape, Continuous f ∧ ∀ x, f x ∈ board ∧ f x ∈ strip ∧
      finiteTest nextBit (f x) torch 1 ∧ (finiteTest nextBit (f x) torch 0 ↔ x ∈ S) := by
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
  obtain ⟨f,c,m⟩ := tape_sizes v w h b
  exact ⟨f,c,fun x => ⟨(m x).1,(m x).2.1,((m x).2.2.2.1 1).mpr (mem_univ x),
    (m x).2.2.2.1 0⟩⟩

theorem two_tape_not_borel : ∃ f : Word → Tape, Continuous f ∧
    (∀ x, f x ∈ strip ∧ finiteTest nextBit (f x) torch 1) ∧
    ¬MeasurableSet {x | finiteTest nextBit (f x) torch 0} := by
  obtain ⟨j,v,w⟩ := bit_path
  obtain ⟨f,c,b⟩ := two_tape v w upper
  refine ⟨f,c,fun x => ⟨(b x).2.1,(b x).2.2.1⟩,?_⟩
  rw [show {x | finiteTest nextBit (f x) torch 0} = DC from Set.ext fun x => (b x).2.2.2]
  exact central_not_borel
end
end Lens

#print axioms Lens.tape_exact
#print axioms Lens.all_tape_sizes
#print axioms Lens.two_tape
#print axioms Lens.two_tape_not_borel
