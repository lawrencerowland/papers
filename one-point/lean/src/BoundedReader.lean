import ReaderBlocks
/-! On every automatic record, the right-ideal premise implies the full return test. The size of the machine bounds the necessary number of marks. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}
variable {D : Reader Q}

theorem positive_base (D : Reader Q) : 0 < D.base := Nat.lt_trans Nat.zero_lt_one D.large

theorem reader_width [Fintype Q] (a : firstState D x) (o : Q → Bool) :
    gridWidth (readerWord D x o) (Fintype.card Q) := by
  intro n
  refine ⟨D.base^n,pow_pos (positive_base D) _,
    fun j i => o (D.scan n i ((Fintype.equivFin Q).symm j)),fun k =>
      ⟨Fintype.equivFin _ (pass D x k),fun i l => ?_⟩⟩
  simp only [readerWord,comp_apply,aligned_read a (l.trans (Nat.lt_pow_self D.large _)),
    Equiv.symm_apply_apply]

theorem reader_plan [Fintype Q] (a : firstState D x)
    (h : Inside.RightSide.hyper (positiveDates (days (readerWord D x o)))) :
    ∃ F : Finset (Orbit.Phase (readerWord D x o)),
      (F : Set _) ⊆ onLamp (readerWord D x o) ∧ F.card ≤ Fintype.card Q ∧
      (o x = false → F.card < Fintype.card Q) ∧
      irredundant Orbit.step (Orbit.start (readerWord D x o)) (F : Set _) := by
  obtain ⟨F,g,s,l,e⟩ := grid_plan (reader_width a o) h
  have z : readerWord D x o 0 = o x := congrArg o (a 0)
  exact ⟨F,g,s,fun f => l (z.trans f),e⟩

theorem automatic_answer [Finite Q] (a : firstState D x) (o : Q → Bool) :
    Inside.RightSide.hyper (positiveDates (days (readerWord D x o))) ↔
      days (readerWord D x o) ∈ central := by
  letI := Fintype.ofFinite Q
  exact grid_answer (reader_width a o)

theorem ordinary_automatic [Finite Q] (l : 1 < b) (a : A 0 x = x) (o : Q → Bool) :
    let w := readerWord (normalReader l A) x o
    Inside.RightSide.hyper (positiveDates (days w)) ↔ days w ∈ central :=
  automatic_answer (zero_start l a) o
end
end Lens

#print axioms Lens.positive_base
#print axioms Lens.reader_width
#print axioms Lens.reader_plan
#print axioms Lens.automatic_answer
#print axioms Lens.ordinary_automatic
