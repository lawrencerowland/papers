import TileEntry
import OneRightIdeal
import DiaryLimits
import AvoidFrontiers
/-! Somewhere the difficult record must disagree often. In particular changing finitely many dates cannot give an automatic record. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {w : Word} {m n i j k d t : ℕ} {x y : Orbit.Phase w}
variable {F : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}
variable {L R : Set Inside.Beta} {p : Inside.Beta}

theorem hyper_agree {A B C : Dates} (h : ¬PS C) (k : ∀ t, t ∉ C → (t ∈ A ↔ t ∈ B)) :
    Inside.RightSide.hyper (positiveDates A) → Inside.RightSide.hyper (positiveDates B) := by
  rintro ⟨R,v,b⟩
  refine ⟨R,v,fun p l e => ?_⟩
  obtain ⟨L,u,w⟩ := left_extension v l
  have a : positiveDates C ∉ p := fun d => h (ideal_large u w d)
  have r := Ultrafilter.compl_mem_iff_not_mem.mpr a
  exact Filter.mem_of_superset (inter_mem (b p l e) r) fun i h => (k i.val h.2).mp h.1

theorem record_gap {A B : Dates} (a : Inside.RightSide.hyper (positiveDates A))
    (g : A ∉ central) (l : Inside.RightSide.hyper (positiveDates B) → B ∈ central) :
    PS ((A \ B) ∪ (B \ A)) := by
  by_contra h
  have k : ∀ t, t ∉ (A \ B) ∪ (B \ A) → (t ∈ A ↔ t ∈ B) :=
    fun _ u => ⟨fun v => by_contra fun w => u (Or.inl ⟨v,w⟩),
      fun v => by_contra fun w => u (Or.inr ⟨v,w⟩)⟩
  exact g ((insensitive h k).mpr (l (hyper_agree h k a)))

theorem pin_disagrees {B : Dates} (l : Inside.RightSide.hyper (positiveDates B) → B ∈ central) :
    PS ((days pinWord \ B) ∪ (B \ days pinWord)) :=
  record_gap both_colours.1 (by rw [pin_days]; exact fails_diary) l

theorem different_observations (a : boundedTiles w d) (r : Uniform w) (u : IsOpen U) :
    PS ((days pinWord \ Diary Orbit.step x U) ∪ (Diary Orbit.step x U \ days pinWord)) :=
  pin_disagrees (tile_dates a r u).mp

theorem no_digit_copy {Q : Type} [Finite Q] {D : Reader Q} {z : Q}
    (a : firstState D z) (o : Q → Bool) :
    PS ((days pinWord \ days (readerWord D z o)) ∪ (days (readerWord D z o) \ days pinWord)) :=
  pin_disagrees (automatic_answer a o).mp
end
end Lens

#print axioms Lens.hyper_agree
#print axioms Lens.record_gap
#print axioms Lens.pin_disagrees
#print axioms Lens.different_observations
#print axioms Lens.no_digit_copy
