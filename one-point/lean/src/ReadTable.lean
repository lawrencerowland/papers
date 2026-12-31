import ReaderColumns
/-! Testing both kinds of centrality by the finite table of idempotent transformations. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {Q : Type} [Finite Q] {D : Reader Q} {x y : Q} {o : Q → Bool}
variable {p : Inside.Beta} {L R : Set Inside.Beta} {w : Word} {n d b : ℕ}
variable {f g : Q → Q} {K : Set (Orbit.Phase (readerWord D x o))}

def yesCells (x : Q) (o : Q → Bool) := {f : Q → Q | o (f x) = true}

theorem read_column (l : settled D) (a : firstState D x) (o : Q → Bool)
    (e : p+p=p) :
    (travel Orbit.step p (Orbit.start (readerWord D x o))).val =
      readerWord D (columnAt (compressed D) p x) o := by
  funext i
  let w := readerWord D x o
  let F (z : Orbit.Phase w) := z.val i
  have c : Continuous F := (continuous_apply _).comp continuous_subtype_val
  have r : Tendsto (fun n : ℕ+ => F (Orbit.step^[n.val] (Orbit.start w))) (p : Filter ℕ+)
      (𝓝 (F (travel Orbit.step p (Orbit.start w)))) :=
    (c.tendsto _).comp (travel_at _ _ _)
  refine tendsto_nhds_unique r (tendsto_const_nhds.congr' ?_)
  filter_upwards [column_value (compressed D) p,
    Inside.divisibility e (pow_pos (positive_base D) (i+1))] with m h j
  dsimp only [F]
  rw [Orbit.evaluate,Nat.add_comm m.val,←h]
  exact congrArg o (compressed_action l a j).symm

theorem read_yes (l : settled D) (a : firstState D x) (o : Q → Bool)
    (p : Inside.Beta) (e : p+p=p) :
    positiveDates (days (readerWord D x o)) ∈ p ↔
      columnAt (compressed D) p ∈ yesCells x o := by
  rw [words_days,travel_days (words_clopen _)]
  simp only [onLamp,mem_setOf_eq,read_column l a o e]
  change o (D.scan 0 0 _) = true ↔ _
  rw [D.nil]
  rfl

theorem read_strong (l : settled D) (a : firstState D x) (o : Q → Bool) :
    Inside.Strong (positiveDates (days (readerWord D x o))) ↔
      leftTable (compressed D) (yesCells x o) :=
  table_left_iff (compressed_table l) (read_yes l a o)

theorem read_right (l : settled D) (a : firstState D x) (o : Q → Bool) :
    Inside.RightSide.hyper (positiveDates (days (readerWord D x o))) ↔
      rightTable (compressed D) (yesCells x o) :=
  table_right_iff (compressed_table l) (read_yes l a o)

theorem read_returns (l : settled D) (a : firstState D x) (o : Q → Bool) :
    days (readerWord D x o) ∈ central ↔ rightTable (compressed D) (yesCells x o) :=
  (automatic_answer a o).symm.trans (read_right l a o)
end
end Lens

#print axioms Lens.read_column
#print axioms Lens.read_yes
#print axioms Lens.read_strong
#print axioms Lens.read_right
#print axioms Lens.read_returns
