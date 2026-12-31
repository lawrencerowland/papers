import FullColumns
/-! A finite Rees matrix action with row, group offset and column. There is one idempotent per entry up to repeated columns. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {I J G : Type} [AddCommGroup G] {P : J → I → G}
variable {x y : I × G} {a b : G} {i r u : I} {j k : J} {f g : I × G → I × G}
variable {D : Reader (I × G)} {o : I × G → Bool}

def rectMap (P : J → I → G) (i : I) (a : G) (j : J) (y : I × G) : I × G :=
  (i,a + (y.2 - P j y.1))

def matrixMoves (P : J → I → G) := {f | ∃ i a j, rectMap P i a j = f}
def cellMap (P : J → I → G) (i : I) (j : J) := rectMap P i (P j i) j

theorem matrix_product (P : J → I → G) (i r : I) (a b : G) (j k : J) :
    rectMap P i a j ∘ rectMap P r b k = rectMap P i (a + (b - P j r)) k := by
  funext x
  simp only [comp_apply,rectMap,Prod.mk.injEq,true_and]
  abel

theorem matrix_closed (P : J → I → G) :
    ∀ f ∈ matrixMoves P, ∀ g ∈ matrixMoves P, f ∘ g ∈ matrixMoves P := by
  rintro _ ⟨i,a,j,rfl⟩ _ ⟨r,b,k,rfl⟩
  exact ⟨_,_,_,(matrix_product _ _ _ _ _ _ _).symm⟩

theorem all_reachable [Nonempty J] (P : J → I → G) (x y : I × G) :
    ∃ f ∈ matrixMoves P, f x = y := by
  let j : J := Classical.arbitrary J
  refine ⟨_,⟨y.1,y.2-(x.2-P j x.1),j,rfl⟩,?_⟩
  simp only [rectMap,sub_add_cancel,Prod.mk.eta]

theorem fixes_own (P : J → I → G) (i : I) (j : J) (a : G) :
    cellMap P i j (i,a) = (i,a) := by
  simp [cellMap,rectMap,add_comm]

theorem matrix_cell (h : fullAlphabet D (matrixMoves P)) (i : I) (j : J) :
    cellMap P i j ∈ cells (compressed D) := by
  refine ⟨?_,?_⟩
  · rw [complete_column h (matrix_closed P)]
    exact ⟨_,_,_,rfl⟩
  funext x
  exact fixes_own _ _ _ _

theorem every_cell (h : fullAlphabet D (matrixMoves P)) (t : f ∈ cells (compressed D)) :
    ∃ i j, cellMap P i j = f := by
  have w := t.1
  rw [complete_column h (matrix_closed P)] at w
  obtain ⟨i,a,j,rfl⟩ := w
  have d := congrArg Prod.snd (congrFun t.2 (i,P j i))
  simp only [comp_apply,rectMap,sub_self,add_zero] at d
  have q : a = P j i := sub_eq_zero.mp (add_left_cancel
    (d.trans (add_zero a).symm))
  exact ⟨i,j,by rw [q];rfl⟩
end
end Lens

#print axioms Lens.matrix_product
#print axioms Lens.matrix_closed
#print axioms Lens.all_reachable
#print axioms Lens.fixes_own
#print axioms Lens.matrix_cell
#print axioms Lens.every_cell
