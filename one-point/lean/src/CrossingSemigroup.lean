import InsideSemigroup
/-! One minimal right ideal has all its idempotents inside any given closed subsemigroup meeting each minimal left ideal. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q r : Inside.Beta} {L M S R : Set Inside.Beta} {A : Inside.Days}

def throughClosed (A : Inside.Days) :=
  ∃ S, cutsLeft S ∧ ∀ p ∈ S, A ∈ p

theorem has_rectangle (u : cutsLeft S) :
    ∃ R, Inside.RightSide.minimalRight R ∧ ∀ p ∈ R, p+p=p → p ∈ S := by
  obtain ⟨L,_,v⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨M,b,h,y⟩ := take_internal u v
  obtain ⟨e,d,r⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left M h.1 h.2.1.isCompact
    (fun a w => h.2.2 a (b w).1)
  have g := Inside.RightSide.from_left v (b d).2 r
  refine ⟨_,g,fun p a z => ?_⟩
  obtain ⟨N,k,l⟩ := left_extension g a
  obtain ⟨s,t,f⟩ := u.2.2 N k
  obtain ⟨q,o,j⟩ := y _ (h.2.2 s t e d) _ d
  let w := e+q+s
  have i : w ∈ N := k.1.2 _ s f
  have c : w ∈ S := u.2.1 _ (u.2.1 _ (b d).1 _ o) _ t
  have m : w+e = e := by
    dsimp [w]
    rw [add_assoc,add_assoc,j,r]
  have n : e+p=p := left_unit g (show e ∈ range (fun q => e+q) from ⟨_,r⟩) r a
  have x : w=p := calc
    w = w+p := (Inside.right_unit k l z i).symm
    _ = w+(e+p) := congrArg (w+·) n.symm
    _ = p := by rw [←add_assoc,m,n]
  exact x ▸ c

theorem closed_implies_right (h : throughClosed A) : Inside.RightSide.hyper A := by
  obtain ⟨S,u,a⟩ := h
  obtain ⟨M,w,b⟩ := has_rectangle u
  exact ⟨M,w,fun p l e => a p (b p l e)⟩
end
end Lens

#print axioms Lens.has_rectangle
#print axioms Lens.closed_implies_right
