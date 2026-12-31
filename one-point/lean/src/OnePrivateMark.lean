import RawPositions
/-! A single preassigned lit mark is sufficient for precisely one specified bank. Every coordinate is essential even to the question about that mark. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {A B : Bank} {i j n k t m a b : ℕ} {p₀ q₀ : ℕ × ℕ × ℕ} {H U : Dates}
variable {Y : Type} {R : Bank → ℕ → Y}


theorem single_challenge : challenge (key 0) = {dot 0} := by
  rw [indexed]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (has_spots _))
  rintro _ ⟨i,rfl⟩
  change dot i.val ∈ {dot 0}
  rw [show i.val = 0 by omega]
  exact mem_singleton _

theorem identifies_mark (b : HasClique (A (key 0))) :
    ∃ y ∈ torch, ∀ B, Chorus.carries nextBit (beginTape B) {y} ↔ B = A := by
  obtain ⟨s,c⟩ := code_exists b
  let z := dot 0
  have l : z ∈ challenge (key 0) := by rw [single_challenge];exact mem_singleton _
  have d := tape_carry c l
  rw [single_challenge,image_singleton] at d
  refine ⟨litTape A s z z,light_on _ _ _ _,fun B => ⟨fun h => ?_,by rintro rfl;exact d⟩⟩
  by_contra e
  have r := required_below (s:=s) (z:=z) (B:=A)
    (singleton_subset_iff.mpr (mem_range_self _)) h
  rw [other_bank (Ne.symm e)] at r
  have u : litTape A s z (dot 1) = litTape A s z z := r (mem_image_of_mem _ (mem_univ _))
  have a := congrArg screen u
  rw [own_screen,own_screen] at a
  exact one_ne_zero (α:=ℕ) (dot_inj a)

theorem exact_mark :
    ∃ y ∈ torch, ∀ B, Chorus.carries nextBit (beginTape B) {y} ↔ B = allGraph :=
  identifies_mark ⟨univ,fun n => ⟨_,mem_univ n,le_rfl⟩,fun _ _ _ _ _ => rfl⟩

theorem panel_all (A B : Bank) :
    (∀ K, Chorus.carries nextBit (beginTape A) K ↔ Chorus.carries nextBit (beginTape B) K)
      ↔ A = B := by
  refine ⟨fun h => by_contra fun d => ?_,by rintro rfl;exact fun _ => Iff.rfl⟩
  exact (all_comparisons tape_minimal).mp h ⟨_,differ_often d⟩

theorem panel_selected (A B : Bank) :
    (∀ U, IsOpen U → ∀ H, observes nextBit (beginTape A) U H ↔
      observes nextBit (beginTape B) U H) ↔ A = B :=
  (same_questions continuous_next tape_minimal).trans ((panel_all B A).trans eq_comm)
end
end Lens

#print axioms Lens.single_challenge
#print axioms Lens.identifies_mark
#print axioms Lens.exact_mark
#print axioms Lens.panel_all
#print axioms Lens.panel_selected
