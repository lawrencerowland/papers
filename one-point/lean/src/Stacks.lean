import ManyObservers
/-! An auxiliary shift assembled from finite binary blocks with optional one-place gaps. Every word at one level occurs inside each block of the next. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Blue.Signal
variable {F G : Set Block} {x y z : Block} {i j k g a m n : ℕ}

inductive assembled (F : Set Block) : Block → Prop
  | piece {x} : x ∈ F → assembled F x
  | add {x y g} : g ≤ 1 → assembled F x → assembled F y →
      assembled F (Signal.join x g y)

theorem assembled_down (h : assembled G x) (p : ∀ v ∈ G, assembled F v) :
    assembled F x := by
  induction h with
  | piece b => exact p _ b
  | add a _ _ l r => exact .add a l r

theorem assembled_near (h : assembled F x) (p : a ≤ x.n) :
    ∃ y ∈ F, ∃ t, At y x t ∧ t ≤ a+1 ∧ a ≤ t+y.n := by
  induction h generalizing a with
  | piece b => exact ⟨_,b,0,At.self _,by omega,by omega⟩
  | @add x y g small _ _ hx hy =>
    change a ≤ x.n + g + y.n at p
    by_cases q : a ≤ x.n
    · obtain ⟨z,b,t,l,o,u⟩ := hx q
      exact ⟨z,b,0+t,l.thenAt (Signal.front x g y),by omega,by omega⟩
    · obtain ⟨z,b,t,l,o,u⟩ := hy (show a-(x.n+g) ≤ y.n by omega)
      exact ⟨z,b,x.n+g+t,l.thenAt (Signal.back x g y),by omega,by omega⟩

structure Catalogue where
  words : Set Block
  main : Block
  chosen : main ∈ words
  small : words.Finite

theorem compiled (D : Catalogue) :
    ∃ r : Block, assembled D.words r ∧ ∀ y ∈ D.words, ∃ a, At y r a := by
  suffices ∀ E ⊆ D.words, E.Finite →
      ∃ r, assembled D.words r ∧ ∀ y ∈ E, ∃ a, At y r a from this _ Subset.rfl D.small
  intro E b f
  revert b
  refine Set.Finite.induction_on f (fun _ => ⟨_,.piece D.chosen,by simp⟩) @fun x E _ _ ih b => ?_
  · obtain ⟨r,a,g⟩ := ih ((subset_insert _ _).trans b)
    refine ⟨Signal.join x 0 r,.add (by decide) (.piece (b (mem_insert _ _))) a,?_⟩
    intro y h
    rcases mem_insert_iff.mp h with rfl|k
    · exact ⟨_,Signal.front _ _ _⟩
    obtain ⟨u,v⟩ := g y k
    exact ⟨_,v.thenAt (Signal.back _ _ _)⟩

def passage (D : Catalogue) := (compiled D).choose

def nextCatalogue (D : Catalogue) : Catalogue where
  words := (fun x => Signal.join x 0 (passage D)) '' D.words ∪
    (fun x => Signal.join x 1 (passage D)) '' D.words
  main := Signal.join D.main 0 (passage D)
  chosen := Or.inl (mem_image_of_mem _ D.chosen)
  small := (D.small.image _).union (D.small.image _)

def unitBit (b : Bool) : Block := ⟨1,fun _ => b,by decide⟩

def catalog : ℕ → Catalogue
  | 0 => ⟨{unitBit false,unitBit true},unitBit false,mem_insert _ _,
      (finite_singleton _).insert _⟩
  | n+1 => nextCatalogue (catalog n)

def primary (n : ℕ) := (catalog n).main
def stockpile (n : ℕ) := (catalog n).words
end
end Lens

#print axioms Lens.assembled_down
#print axioms Lens.assembled_near
#print axioms Lens.compiled
