import InputDays
/-! For the same input space programme all families together, using a single graph reduction for each distinct column. At a given day, changing other columns has no effect. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

variable {H : Shade → Dates}

theorem book {j : P → Baire} (u : Continuous j) (v : Injective j) :
    ∃ T : Set P → P → Graph, ∀ S, AnalyticSet S →
      Continuous (T S) ∧ ∀ x, HasClique (T S x) ↔ x ∈ S := by
  have h (S : Set P) : ∃ g : P → Graph, AnalyticSet S →
      Continuous g ∧ ∀ x, HasClique (g x) ↔ x ∈ S := by
    by_cases w : AnalyticSet S
    · obtain ⟨g,c,b⟩ := one_column u v w
      exact ⟨g,fun _ => ⟨c,b⟩⟩
    · exact ⟨fun _ _ _ => false,fun q => (w q).elim⟩
  exact Classical.axiomOfChoice h

def localised {X : Type} [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue)
    (D : Set X) (H : Shade → Dates) (P : Type) [TopologicalSpace P] :=
  ∃ F : (Shade → Set P) → P → X,
    (∀ E x, F E x ∈ D) ∧
    (∀ E, obeys E → columns E → Continuous (F E) ∧
      ∀ x V, IsClopen V → (Diary T (F E x) (L ∩ c ⁻¹' V) ∈ central ↔ x ∈ E V)) ∧
    (∀ t, ∃ V, IsClopen V ∧ ∀ E B x y, (t ∈ H V → E V = B V ∧ x = y) →
      c (T^[t] (F E x)) = c (T^[t] (F B y)))

theorem all_programs {j : P → Baire} (u : Continuous j) (v : Injective j) (d : placed H) :
    localised step lamp display insidePanel H P := by
  obtain ⟨T,q⟩ := book u v
  let g := fun (E : Shade → Set P) x i => T (E (ask i)) x
  refine ⟨fun E x => start (g E x),fun _ _ => mem_range_self _,?_,?_⟩
  · intro E r h
    have w := fun i => q _ (h _ (clopen i))
    have a : Continuous (g E) := continuous_pi fun i => (w i).1
    exact ⟨start_cont.comp a,fun x _ => correct r x (A:=g E x) (fun i => (w i).2 x)⟩
  · intro n
    obtain ⟨i,a,b,w⟩ := local_input d n
    refine ⟨ask i,clopen i,fun E B x y h => w _ _ fun e => ?_⟩
    obtain ⟨q,rfl⟩ := h e
    simp only [g,q]

theorem same_outside {a b : State} (d : placed H) (p' : a ∈ insidePanel) (q : b ∈ insidePanel)
    (w : ∀ V, IsClopen V → t ∉ H V) :
    display (step^[t] a) = display (step^[t] b) := by
  obtain ⟨A,rfl⟩ := p'
  obtain ⟨B,rfl⟩ := q
  obtain ⟨i,a,b,p⟩ := local_input d t
  exact p A B fun e => (w _ (clopen _) e).elim

end
end Lens

#print axioms Lens.book
#print axioms Lens.all_programs
#print axioms Lens.same_outside
