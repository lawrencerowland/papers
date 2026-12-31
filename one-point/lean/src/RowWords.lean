import ReadTable
/-! An unrestricted target in the orbit closure contains a working plan just when it contains one row of words, with repetitions removed. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {Q : Type} [Finite Q] {D : Reader Q} {x y : Q} {o : Q → Bool}
variable {p : Inside.Beta} {L R : Set Inside.Beta} {w : Word} {n d b : ℕ}
variable {f g : Q → Q} {K : Set (Orbit.Phase (readerWord D x o))}
variable {G H : Set Word}

def rowWords (D : Reader Q) (x : Q) (o : Q → Bool) (g : Q → Q) :=
  {v | ∃ f ∈ cells (compressed D), g ∘ f = f ∧ readerWord D (f x) o = v}

def acceptsWords (w : Word) (G : Set Word) :=
  ∃ K : Set (Orbit.Phase w), Chorus.carries Orbit.step (Orbit.start w) K ∧
    Subtype.val '' K ⊆ G

theorem powers_witness (a : gridWidth w d) (G : Set Word) :
    acceptsWords w G ↔ ∃ R, Inside.RightSide.minimalRight R ∧ ∀ p ∈ R, p+p=p →
      (travel Orbit.step p (Orbit.start w)).val ∈ G := by
  constructor
  · rintro ⟨K,h,l⟩
    obtain ⟨R,u,j⟩ := inside_minimal (Orbit.cont w) h.1
      (finite_parties (Orbit.cont w) fun _ b => exact_land (Orbit.cont w) h b)
    exact ⟨R,u,fun p t e => l ⟨_,j (subset_closure ⟨p,t,e,rfl⟩),rfl⟩⟩
  rintro ⟨R,u,l⟩
  let K := rightMarks Orbit.step (Orbit.start w) R
  have b : K.Finite := by
    apply (grid_finite a).subset
    rintro _ ⟨p,_,e,rfl⟩ i z
    exact travel_power e z _ _
  have h : inspections Orbit.step (Orbit.start w) (closure K) (closure K) :=
    actual_inspections (Orbit.cont w) u
  rw [b.isClosed.closure_eq] at h
  refine ⟨K,(finite_twins (Orbit.cont w) b).mp h,?_⟩
  rintro _ ⟨_,⟨p,t,e,rfl⟩,rfl⟩
  exact l _ t e

theorem covers_row (l : settled D) (a : firstState D x) (o : Q → Bool) (G : Set Word) :
    acceptsWords (readerWord D x o) G ↔
      ∃ g ∈ cells (compressed D), rowWords D x o g ⊆ G := by
  letI := Fintype.ofFinite Q
  let P := fun p => (travel Orbit.step p (Orbit.start (readerWord D x o))).val ∈ G
  let V := {f : Q → Q | readerWord D (f x) o ∈ G}
  have h : ∀ p : Inside.Beta, p+p=p → (P p ↔ columnAt (compressed D) p ∈ V) := by
    intro p e
    dsimp only [P]
    rw [read_column l a o e]
    rfl
  rw [powers_witness (reader_width a o) G,table_right_iff (compressed_table l) h]
  constructor
  · rintro ⟨g,u,d⟩
    refine ⟨g,u,?_⟩
    rintro _ ⟨f,c,e,rfl⟩
    exact d _ c e
  rintro ⟨g,u,d⟩
  exact ⟨g,u,fun f c e => d ⟨f,c,e,rfl⟩⟩
end
end Lens

#print axioms Lens.powers_witness
#print axioms Lens.covers_row
