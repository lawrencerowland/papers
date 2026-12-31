import DisplayMatrix
/-! With one distinguished zero row, the two finite tests reduce to the two orders of quantifiers on entries. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {I J G : Type} [AddCommGroup G] {P : J → I → G}
variable {x y : I × G} {a b : G} {i r u : I} {j k : J} {f g : I × G → I × G}
variable {D : Reader (I × G)} {o : I × G → Bool}

theorem cell_start (z : ∀ j, P j u = 0) (i : I) (j : J) :
    cellMap P i j (u,0) = (i,P j i) := by simp [cellMap,rectMap,z]

theorem same_column (P : J → I → G) (i r : I) (j : J) :
    cellMap P i j ∘ cellMap P r j = cellMap P i j := by
  simp only [cellMap,matrix_product,sub_self,add_zero]

theorem same_line (P : J → I → G) (i : I) (j k : J) :
    cellMap P i j ∘ cellMap P i k = cellMap P i k :=
  funext fun _ => fixes_own _ _ _ _

theorem forced_line (e : cellMap P i j ∘ cellMap P r k = cellMap P r k) : i = r :=
  congrArg Prod.fst (congrFun e (i,0))

theorem per_column (h : fullAlphabet D (matrixMoves P)) (z : ∀ j, P j u = 0)
    (o : I × G → Bool) :
    leftTable (compressed D) (yesCells (u,0) o) ↔ ∀ j, ∃ i, o (i,P j i) = true := by
  constructor
  · intro b j
    obtain ⟨f,l,e,d⟩ := b _ (matrix_cell h u j)
    obtain ⟨i,k,rfl⟩ := every_cell h l
    have g := congrFun e (i,P j i)
    rw [comp_apply,fixes_own,
      show cellMap P u j (i,P j i) = (u,0) by simp [cellMap,rectMap,z]] at g
    exact ⟨i,(congrArg o g.symm).trans d⟩
  intro b f l
  obtain ⟨r,j,rfl⟩ := every_cell h l
  obtain ⟨i,t⟩ := b j
  exact ⟨_,matrix_cell h i j,same_column _ _ _ _,(congrArg o (cell_start z i j)).trans t⟩

theorem all_in_row [Nonempty J] (h : fullAlphabet D (matrixMoves P)) (z : ∀ j, P j u = 0)
    (o : I × G → Bool) :
    rightTable (compressed D) (yesCells (u,0) o) ↔ ∃ i, ∀ j, o (i,P j i) = true := by
  constructor
  · rintro ⟨g,l,c⟩
    obtain ⟨i,k,rfl⟩ := every_cell h l
    exact ⟨i,fun j => (congrArg o (cell_start z i j).symm).trans
      (c _ (matrix_cell h i j) (same_line _ _ _ _))⟩
  rintro ⟨i,t⟩
  refine ⟨_,matrix_cell h i (Classical.arbitrary J),fun f v d => ?_⟩
  obtain ⟨r,j,rfl⟩ := every_cell h v
  obtain rfl := forced_line d
  exact (congrArg o (cell_start z _ j)).trans (t j)
end
end Lens

#print axioms Lens.cell_start
#print axioms Lens.same_column
#print axioms Lens.same_line
#print axioms Lens.forced_line
#print axioms Lens.per_column
#print axioms Lens.all_in_row
