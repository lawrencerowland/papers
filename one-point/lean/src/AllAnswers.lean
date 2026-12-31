import Survey
/-! Exact survey cost. A future day chosen in advance can read any requested value. Fewer starts cannot distinguish all open questions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y z : Tape} {U V K : Set Tape} {t n m : ℕ} {b : Word}
variable {X : Type} {D E : Set X} {f : Tape → X}

theorem patch_onto (b : Word) {c : Hue → X} (h : Surjective c) :
    SurjOn (decoded c) (exceptionPatch b) univ := by
  intro x _
  obtain ⟨g,rfl⟩ := h x
  let o := addRow b (@id Baire) (fun _ => 0)
  let y := litTape allGraph (fun _ => false) 0 (tracks (graphOf o) g)
  have s : screen y = tracks (graphOf o) g := own_screen _ _ _ _
  have e : identityOf y = graphOf o := by rw [identityOf,s,track_left]
  exact ⟨y,⟨lit_aligned _ _ _ _,light_on _ _ _ _,⟨(graphOf o,g),s.symm⟩,labelled_row e⟩,
    by rw [decoded,s,track_right]⟩

theorem answer_day (h : SurjOn f (exceptionPatch b) univ) (r : 0 < n) :
    ∃ v : X → Tape, Injective v ∧ ∀ z, nextBit^[n] (v z) ∈ exceptionPatch b ∧
      f (nextBit^[n] (v z)) = z := by
  have a (z : X) : ∃ x : Tape, nextBit^[n] x ∈ exceptionPatch b ∧ f (nextBit^[n] x) = z := by
    obtain ⟨y,s,rfl⟩ := h (mem_univ z)
    obtain ⟨x,_,rfl⟩ := power_onto continuous_next tape_minimal r (power_start nextBit y n)
    exact ⟨x,s,rfl⟩
  choose v w g using a
  refine ⟨v,?_,fun z => ⟨w z,g z⟩⟩
  intro y z q
  exact (g y).symm.trans ((congrArg (f ∘ nextBit^[n]) q).trans (g z))

theorem answer_lower {P : Set Tape} (w : inspected b f P = univ) :
    ∃ v : X → Tape, Injective v ∧ range v ⊆ P := by
  have a (z : X) : z ∈ inspected b f P := by rw [w];exact mem_univ _
  choose v h g using a
  have r (z : X) : z ∈ inspected b f {v z} := ⟨v z,mem_singleton _,g z⟩
  refine ⟨v,fun y z d => ?_,range_subset_iff.mpr h⟩
  exact one_answer b f (v y) (r y) (by rw [d];exact r z)

theorem accidental_dense (h : SurjOn f (exceptionPatch b) univ) (e : D ≠ E) (n : ℕ) :
    Dense {x | ∃ t > n, ¬(t ∈ Diary nextBit x (occasional b f D) ↔
      t ∈ Diary nextBit x (occasional b f E))} := by
  apply sporadic_dense continuous_next tape_minimal _ n
  intro r
  apply e
  ext z
  obtain ⟨y,a,rfl⟩ := h (mem_univ z)
  exact (inside_patch a).symm.trans ((Set.ext_iff.mp r y).trans (inside_patch a))
end
end Lens

#print axioms Lens.patch_onto
#print axioms Lens.answer_day
#print axioms Lens.answer_lower
#print axioms Lens.accidental_dense
