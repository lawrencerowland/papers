import RowWords
/-! The inclusion-minimal rows of distinct output words are exactly the inclusion-minimal comparison plans. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {Q : Type} [Finite Q] {D : Reader Q} {x y : Q} {o : Q → Bool}
variable {p : Inside.Beta} {L R : Set Inside.Beta} {w : Word} {n d b : ℕ}
variable {f g : Q → Q} {K : Set (Orbit.Phase (readerWord D x o))}
variable {G H : Set Word}

def leastByInclusion (A : Set Word → Prop) (G : Set Word) :=
  A G ∧ ∀ H ⊆ G, A H → H = G

def smallestRow (D : Reader Q) (x : Q) (o : Q → Bool) (G : Set Word) :=
  (∃ g ∈ cells (compressed D), rowWords D x o g = G) ∧
  ∀ f ∈ cells (compressed D), rowWords D x o f ⊆ G → rowWords D x o f = G

theorem minimum_words (w : Word) (G : Set Word) :
    (∃ K : Set (Orbit.Phase w), irredundant Orbit.step (Orbit.start w) K ∧
      Subtype.val '' K = G) ↔ leastByInclusion (acceptsWords w) G := by
  constructor
  · rintro ⟨K,h,rfl⟩
    refine ⟨⟨_,h.1,Subset.rfl⟩,?_⟩
    rintro H u ⟨J,b,g⟩
    have e : J = K := by
      apply h.2 _ _ b
      intro y v
      obtain ⟨z,t,w⟩ := u (g (mem_image_of_mem _ v))
      exact (Subtype.ext w : z = y) ▸ t
    subst J
    exact Subset.antisymm u g
  rintro ⟨⟨K,c,h⟩,l⟩
  have g := l _ h ⟨K,c,Subset.rfl⟩
  refine ⟨K,⟨c,fun J u d => Subset.antisymm u ?_⟩,g⟩
  have e := l _ ((image_mono u).trans h) ⟨J,d,Subset.rfl⟩
  intro y v
  obtain ⟨z,t,s⟩ := e.symm.subset (h (mem_image_of_mem _ v))
  exact (Subtype.ext s : z = y) ▸ t

theorem table_plans (l : settled D) (a : firstState D x) (o : Q → Bool) (G : Set Word) :
    (∃ K : Set (Orbit.Phase (readerWord D x o)),
      irredundant Orbit.step (Orbit.start (readerWord D x o)) K ∧ Subtype.val '' K = G) ↔
        smallestRow D x o G := by
  rw [minimum_words]
  constructor
  · rintro ⟨h,g⟩
    have y (f) (i : f ∈ cells (compressed D)) (r : rowWords D x o f ⊆ G) :
        rowWords D x o f = G :=
      g _ r ((covers_row l a o _).mpr ⟨f,i,Subset.rfl⟩)
    obtain ⟨f,i,r⟩ := (covers_row l a o G).mp h
    exact ⟨⟨f,i,y _ i r⟩,y⟩
  rintro ⟨⟨f,i,rfl⟩,g⟩
  refine ⟨(covers_row l a o _).mpr ⟨f,i,Subset.rfl⟩,fun H s y => Subset.antisymm s ?_⟩
  obtain ⟨v,j,h⟩ := (covers_row l a o H).mp y
  exact (g v j (h.trans s)).symm.subset.trans h
end
end Lens

#print axioms Lens.minimum_words
#print axioms Lens.table_plans
