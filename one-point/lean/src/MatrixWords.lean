import MatrixTable
/-! In a single automatic, uniformly recurrent family the tests have opposite quantifier orders. An arbitrary allowed set of tapes is decided by an entire row. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {I J G : Type} [AddCommGroup G] {P : J → I → G}
variable {x y : I × G} {a b : G} {i r u : I} {j k : J} {f g : I × G → I × G}
variable {D : Reader (I × G)} {o : I × G → Bool}
variable [Finite G] [Finite I] [Nonempty J]

theorem make_matrix (P : J → I → G) (u : I) :
    ∃ (b : ℕ) (l : 1 < b) (A : ℕ → I × G → I × G),
      A 0 = id ∧ fullAlphabet (normalReader l A) (matrixMoves P) :=
  realise_maps ⟨_,u,0,Classical.arbitrary J,rfl⟩

theorem matrix_uniform (h : fullAlphabet D (matrixMoves P)) (x : I × G) (o : I × G → Bool) :
    Uniform (readerWord D x o) :=
  can_restore h (fun y => all_reachable P y x) o

theorem matrix_strong (h : fullAlphabet D (matrixMoves P)) (z : ∀ j, P j u = 0)
    (o : I × G → Bool) :
    Inside.Strong (positiveDates (days (readerWord D (u,0) o))) ↔
      ∀ j, ∃ i, o (i,P j i) = true :=
  (read_strong (identity_settled h.1) (identity_first h.1 _) o).trans (per_column h z o)

theorem matrix_right (h : fullAlphabet D (matrixMoves P)) (z : ∀ j, P j u = 0)
    (o : I × G → Bool) :
    Inside.RightSide.hyper (positiveDates (days (readerWord D (u,0) o))) ↔
      ∃ i, ∀ j, o (i,P j i) = true :=
  (read_right (identity_settled h.1) (identity_first h.1 _) o).trans (all_in_row h z o)

theorem matrix_rows (h : fullAlphabet D (matrixMoves P)) (z : ∀ j, P j u = 0)
    (o : I × G → Bool) (H : Set Word) :
    acceptsWords (readerWord D (u,0) o) H ↔
      ∃ i, ∀ j, readerWord D (i,P j i) o ∈ H := by
  rw [covers_row (identity_settled h.1) (identity_first h.1 _)]
  constructor
  · rintro ⟨g,v,e⟩
    obtain ⟨i,k,rfl⟩ := every_cell h v
    refine ⟨i,fun j => e ⟨_,matrix_cell h i j,same_line _ _ _ _,?_⟩⟩
    rw [cell_start z]
  rintro ⟨i,w⟩
  refine ⟨_,matrix_cell h i (Classical.arbitrary J),?_⟩
  rintro _ ⟨f,v,e,rfl⟩
  obtain ⟨r,j,rfl⟩ := every_cell h v
  obtain rfl := forced_line e
  rw [cell_start z]
  exact w j
end
end Lens

#print axioms Lens.make_matrix
#print axioms Lens.matrix_uniform
#print axioms Lens.matrix_strong
#print axioms Lens.matrix_right
#print axioms Lens.matrix_rows
