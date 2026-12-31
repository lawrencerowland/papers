import PanelInterior
import TableGap
import HalfGrid
/-! A strong set failing the right-ideal test needs two different lit and two different dark projections, all away from the start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T : X → X} {x y z a b j k : X} {U K : Set X}
variable {p q r : Inside.Beta} {L R : Set Inside.Beta}

def offsetMarks (T : X → X) (x : X) : Set X :=
  {y | y ≠ x ∧ ∃ p : Inside.Beta, p+p=p ∧ travel T p x = y}

def splitImage (T : X → X) (x : X) (U : Set X) (y z : X) :=
  y ∈ U ∧ z ∉ U ∧ y ∈ offsetMarks T x ∧ z ∈ offsetMarks T x ∧
    ∃ p ∈ {p : Inside.Beta | ∃ L, Inside.minimalLeft L ∧ p ∈ L},
      p+p=p ∧ travel T p x = z ∧ travel T p y = y

theorem pick_row (c : Continuous T) (o : IsClopen U)
    (h : Inside.Strong (positiveDates (Diary T x U)))
    (w : ¬Inside.RightSide.hyper (positiveDates (Diary T x U)))
    (v : Inside.minimalLeft L) :
    ∃ y z, splitImage T x U y z ∧
      ∃ p ∈ L, p+p=p ∧ travel T p x = y ∧ travel T p z = z := by
  obtain ⟨p,b,e,u⟩ := h _ v
  have l := (travel_days o).mp u
  let R := range (fun q : Inside.Beta => p+q)
  have g : Inside.RightSide.minimalRight R := Inside.RightSide.from_left v b e
  have i : p ∈ R := ⟨p,e⟩
  have t : ∃ q ∈ R, q+q=q ∧ travel T q x ∉ U := by
    by_contra! d
    exact w ⟨R,g,fun q r s => (travel_days o).mpr (d q r s)⟩
  obtain ⟨q,f,d,n⟩ := t
  obtain ⟨M,a,r⟩ := left_extension g f
  have j : travel T p (travel T q x) = travel T q x :=
    (congrFun (travel_add c p q).symm x).trans (by rw [left_unit g i e f])
  have k : travel T q (travel T p x) = travel T p x :=
    (congrFun (travel_add c q p).symm x).trans (by rw [left_unit g f d i])
  have y : travel T p x ≠ x := by
    intro m
    nth_rw 1 [m] at k
    exact n (k.symm ▸ l)
  have z : travel T q x ≠ x := by
    intro m
    nth_rw 1 [m] at j
    exact n (j ▸ l)
  exact ⟨_,_,⟨l,n,⟨y,p,e,rfl⟩,⟨z,q,d,rfl⟩,q,⟨M,a,r⟩,d,rfl,k⟩,p,b,e,rfl,j⟩

theorem two_rows (c : Continuous T) (o : IsClopen U)
    (h : Inside.Strong (positiveDates (Diary T x U)))
    (w : ¬Inside.RightSide.hyper (positiveDates (Diary T x U))) :
    ∃ a b j k, splitImage T x U a b ∧ splitImage T x U j k ∧ a ≠ j ∧ b ≠ k := by
  obtain ⟨M,_,s⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨a,b,v,_⟩ := pick_row c o h w s
  obtain ⟨p,⟨L,r,u⟩,e,l,f⟩ := v.2.2.2.2
  obtain ⟨j,k,t,q,g,d,m,n⟩ := pick_row c o h w r
  have ab : travel T p j = b := by
    rw [←m,←comp_apply (f:=travel T p) (g:=travel T q),←travel_add c,Inside.right_unit r g d u,l]
  have jk : travel T q b = j := by
    rw [←l,←comp_apply (f:=travel T q) (g:=travel T p),←travel_add c,Inside.right_unit r u e g,m]
  refine ⟨a,b,j,k,v,t,fun z => v.2.1 ?_,fun z => t.2.1 ?_⟩
  · rw [←z,f] at ab
    exact ab ▸ v.1
  · rw [z,n] at jk
    exact jk.symm ▸ t.1

end
end Lens

#print axioms Lens.pick_row
#print axioms Lens.two_rows
