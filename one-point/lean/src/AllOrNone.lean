import LampTheorem
/-! One continuous dial for any analytic yes set. At every setting the same answer holds for all proper nonempty clopen colour tests. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

def unanimous (S : Set P) (V : Shade) : Set P :=
  if V = univ then univ else if V = ∅ then ∅ else S

theorem spec (S : Set P) : obeys (unanimous S) := by
  refine ⟨by simp [unanimous],by simp [unanimous,empty_ne_univ],?_⟩
  intro U V _ _ b x w
  by_cases v : V = univ
  · simp [unanimous,v]
  by_cases u : U = ∅
  · simp [unanimous,u,empty_ne_univ] at w
  have g : U ≠ univ := fun e => v (Subset.antisymm (subset_univ _) (e ▸ b))
  have h : V ≠ ∅ := fun e => u (subset_empty_iff.mp (e ▸ b))
  simpa only [unanimous,if_neg g,if_neg u,if_neg v,if_neg h] using w

theorem spec_columns [PolishSpace P] {S : Set P} (v : AnalyticSet S) :
    columns (unanimous S) := by
  intro V _
  rw [unanimous]
  split
  · exact isClosed_univ.analyticSet
  split
  · exact analyticSet_empty
  · exact v

def codes (A : Bank) (b : Prop) :=
  ∀ i, HasClique (A i) ↔ ask i = univ ∨ ((ask i).Nonempty ∧ b)

theorem code_for [PolishSpace P] {j : P → Baire} (v : Continuous j) (w : Injective j)
    {S : Set P} (q : AnalyticSet S) :
    ∃ g : P → Bank, Continuous g ∧ ∀ x, codes (g x) (x ∈ S) := by
  obtain ⟨g,c,b⟩ := program v w (spec_columns q)
  refine ⟨g,c,fun x i => (b x i).trans ?_⟩
  by_cases a : ask i = univ
  · simp [unanimous,a]
  by_cases y : ask i = ∅
  · simp [unanimous,y]
  · simp [unanimous,a,y,nonempty_iff_ne_empty]

theorem all_or_none {b : Prop} (h : codes A b) (o : IsClopen V) (v : V.Nonempty) (q : V ≠ univ) :
    yes A V ↔ b := by
  constructor
  · intro d
    obtain ⟨i,r,l⟩ := any_witness o q d
    rcases (h i).mp r with g|w
    · exact (q (Subset.antisymm (subset_univ _) (g ▸ l))).elim
    exact w.2
  · intro p'
    obtain ⟨i,rfl⟩ := named o
    exact clique_works v ((h i).mpr (Or.inr ⟨v,p'⟩))

end
end Lens

#print axioms Lens.spec
#print axioms Lens.spec_columns
#print axioms Lens.code_for
#print axioms Lens.all_or_none
