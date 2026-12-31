import EnteredTogether
/-! The minimal right ideal test for an open target. A common choice of marks must allow simultaneous approach from inside for every finite list. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem chosen_inside (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (w : Inside.RightSide.minimalRight R)
    (h : ∀ p ∈ R, p+p=p → positiveDates (Diary T x U) ∈ p) :
    insideTogether T (rightMarks T x R) U := by
  apply inside_common.mpr
  intro M v
  obtain ⟨p,b,l,e⟩ := ideal_cross w v
  refine ⟨p,l,fun y a => ⟨selected_agree c w b e y a,?_⟩⟩
  obtain ⟨q,d,k,rfl⟩ := a
  exact (visits_after c m o v l q).mp (by rw [left_unit w b e d];exact h _ d k)

theorem inside_right (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (a : insideTogether T K U) :
    ∃ R, Inside.RightSide.minimalRight R ∧ ∀ q ∈ R, q+q=q → insideFixed T q K U := by
  obtain ⟨L,_,v⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨s,u,w⟩ := inside_common.mp a L v
  obtain ⟨p,b,e,g⟩ := Inside.RightSide.fix_right v u v
  have d := Inside.RightSide.from_left v b e
  refine ⟨_,d,fun q r k => ?_⟩
  obtain ⟨M,z,l⟩ := left_extension d r
  exact inside_fixed_by c m o (inside_fixed_by c m o w v b g) z l (same_right v b e r k)

theorem right_open (c : Continuous T) (m : Minimal T) (o : IsOpen U) :
    Inside.RightSide.hyper (positiveDates (Diary T x U)) ↔
      ∃ K ⊆ closure U, insideTogether T K U ∧ escorts T x K := by
  constructor
  · rintro ⟨M,w,h⟩
    have b := chosen_inside c m o w h
    exact ⟨_,inside_closure b,b,selected_escorts c w⟩
  rintro ⟨K,_,a,j⟩
  obtain ⟨M,w,g⟩ := inside_right c m o a
  refine ⟨M,w,fun p b e => ?_⟩
  obtain ⟨L,v,l⟩ := left_extension w b
  obtain ⟨y,u,r⟩ := escorts_left c j v
  exact (open_coincidence c m o v l (r p l)).mpr (g _ b e _ u).2
end
end Lens

#print axioms Lens.chosen_inside
#print axioms Lens.inside_right
#print axioms Lens.right_open
