import EveryColumn
/-! The exact range on the entire dark fibre, including any continuous choices with no continuous lift. The Boolean and analytic bounds come from the definitions alone. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

def requests {X : Type} [TopologicalSpace X] (T : X → X) (L : Set X)
    (c : X → Hue) (D : Set X) (E : Shade → Set P) :=
  ∃ f : P → X, Continuous f ∧ (∀ a, f a ∈ D) ∧
    ∀ a V, IsClopen V → (Diary T (f a) (L ∩ c ⁻¹' V) ∈ central ↔ a ∈ E V)

def darkFibre {X : Type} (T : X → X) (L : Set X) (W : Dates) :=
  {x | x ∉ L ∧ Diary T x L = W}

def insidePanel := range start
def entire := darkFibre step lamp calendar

theorem part : insidePanel ⊆ entire := by
  rintro _ ⟨a,rfl⟩
  exact ⟨outside a,fixed _ _⟩

theorem compact_panel : IsCompact insidePanel := isCompact_range start_cont

theorem required_order {D : Set State} (w : D ⊆ entire) (a : requests step lamp display D E) :
    obeys E := by
  obtain ⟨f,_,v,b⟩ := a
  refine ⟨fun x => (b x _ isClopen_univ).mp ?_,fun x h => ?_,?_⟩
  · rw [preimage_univ,inter_univ,(w (v x)).2]
    exact lit_days
  · obtain ⟨Y,_,_,_,T,_,m,y,V,o,r,s⟩ := (b x _ isClopen_empty).mpr h
    obtain ⟨t,p',l⟩ := m y V o ⟨y,r⟩
    exact (s t p' l).2.2
  · intro U V o q d x e
    apply (b x V q).mp
    obtain ⟨Y,t,c,m,T,r,g,y,Z,p',l,u⟩ := (b x U o).mpr e
    refine ⟨Y,t,c,m,T,r,g,y,Z,p',l,fun i a s => ?_⟩
    have h := u i a s
    exact ⟨a,h.2.1,d h.2.2⟩

theorem required_columns [PolishSpace P] {D : Set State} (a : requests step lamp display D E) :
    columns E := by
  obtain ⟨f,c,_,b⟩ := a
  intro V o
  have e : E V = {x | Diary step (f x) (filterBy V) ∈ central} := Set.ext fun x => (b x V o).symm
  rw [e]
  exact test_analytic o c

theorem complete [PolishSpace P] {j : P → Baire} (u : Continuous j) (v : Injective j)
    {D : Set State} (a : insidePanel ⊆ D) (b : D ⊆ entire) (E : Shade → Set P) :
    requests step lamp display D E ↔ obeys E ∧ columns E := by
  constructor
  · exact fun h => ⟨required_order b h,required_columns h⟩
  · rintro ⟨r,h⟩
    obtain ⟨g,c,w⟩ := compose u v r h
    exact ⟨_,start_cont.comp c,fun x => a (mem_range_self (g x)),w⟩

theorem entire_fibre [PolishSpace P] {j : P → Baire} (u : Continuous j) (v : Injective j)
    (E : Shade → Set P) :
    requests step lamp display entire E ↔ obeys E ∧ columns E :=
  complete u v part Subset.rfl E

theorem compact_fibre [PolishSpace P] {j : P → Baire} (u : Continuous j) (v : Injective j)
    (E : Shade → Set P) :
    requests step lamp display insidePanel E ↔ obeys E ∧ columns E :=
  complete u v Subset.rfl part E

end
end Lens

#print axioms Lens.part
#print axioms Lens.compact_panel
#print axioms Lens.required_order
#print axioms Lens.required_columns
#print axioms Lens.complete
#print axioms Lens.entire_fibre
#print axioms Lens.compact_fibre
