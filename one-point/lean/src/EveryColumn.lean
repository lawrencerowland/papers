import LampLogic
/-! All analytic columns are realised at once. It suffices that the input space have a continuous injection into Baire space. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

theorem continuous_graph (C : ClosedInput) : Continuous (Nodes.graph C) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply prefix_continuous
  exact fun x => ⟨(Nodes.node j).1,fun y b => Nodes.finite_read C y x i j b⟩

theorem one_column {j : P → Baire} (u : Continuous j) (v : Injective j)
    {S : Set P} (h : AnalyticSet S) :
    ∃ g : P → Graph, Continuous g ∧ ∀ x, HasClique (g x) ↔ x ∈ S := by
  obtain ⟨C,o,e⟩ := via_closed (h.image_of_continuous u)
  refine ⟨_,(continuous_graph C).comp u,fun x => ?_⟩
  have w : HasClique (Nodes.graph C (j x)) ↔ j x ∈ project C :=
    ⟨Nodes.clique_branch o,Nodes.branch_clique⟩
  rw [e] at w
  exact w.trans (v.mem_set_image)

theorem program {j : P → Baire} (u : Continuous j) (v : Injective j)
    (h : columns E) :
    ∃ g : P → Bank, Continuous g ∧ ∀ x i, HasClique (g x i) ↔ x ∈ E (ask i) := by
  choose f c w using fun i : ℕ => one_column u v (h _ (clopen i))
  exact ⟨fun x i => f i x,continuous_pi c,fun x i => w i x⟩

theorem based (r : obeys E) (x : P) (b : ∀ i, HasClique (A i) ↔ x ∈ E (ask i)) :
    legitimate A := by
  intro i v
  by_contra e
  have a := (b i).mp v
  rw [not_nonempty_iff_eq_empty.mp e] at a
  exact r.2.1 x a

theorem correct (r : obeys E) (x : P) (b : ∀ i, HasClique (A i) ↔ x ∈ E (ask i))
    (o : IsClopen V) : yes A V ↔ x ∈ E V := by
  rw [through (based r x b) o]
  constructor
  · rintro (rfl|⟨i,h,s⟩)
    · exact r.1 x
    · exact r.2.2 _ _ (clopen i) o s ((b i).mp h)
  · obtain ⟨i,rfl⟩ := named o
    exact fun d => Or.inr ⟨i,(b _).mpr d,Subset.rfl⟩

theorem compose {j : P → Baire} (u : Continuous j) (v : Injective j)
    (r : obeys E) (h : columns E) :
    ∃ g : P → Bank, Continuous g ∧ ∀ x V, IsClopen V → (yes (g x) V ↔ x ∈ E V) := by
  obtain ⟨g,c,w⟩ := program u v h
  exact ⟨g,c,fun x _ => correct r x (w x)⟩

end
end Lens

#print axioms Lens.continuous_graph
#print axioms Lens.one_column
#print axioms Lens.program
#print axioms Lens.based
#print axioms Lens.correct
#print axioms Lens.compose
