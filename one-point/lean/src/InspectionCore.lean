import InspectionEquivalence
/-! Inside every closed plan that passes the finite tests is a closed subplan whose pairwise distal marks proximal to the start are dense. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

def tightInspection (T : X → X) (x : X) (K : Set X) :=
  IsClosed K ∧ inspections T x K K ∧
    ∀ J ⊆ K, IsClosed J → inspections T x J J → J = K

theorem inside_minimal (c : Continuous T) (w : IsClosed K) (h : inspections T x K K) :
    ∃ R, Inside.RightSide.minimalRight R ∧ closure (rightMarks T x R) ⊆ K := by
  obtain ⟨M,d,l⟩ := has_rectangle (all_landers c w h)
  refine ⟨M,d,closure_minimal ?_ w⟩
  rintro _ ⟨p,a,e,rfl⟩
  exact (l p a e).1

theorem equality_minimal (c : Continuous T) (h : tightInspection T x K) :
    ∃ R, Inside.RightSide.minimalRight R ∧ closure (rightMarks T x R) = K := by
  obtain ⟨M,v,l⟩ := inside_minimal c h.1 h.2.1
  exact ⟨M,v,h.2.2 _ l isClosed_closure (actual_inspections c v)⟩

theorem selected_near (c : Continuous T) :
    ∀ y ∈ rightMarks T x R, meetAt T x y := by
  rintro _ ⟨p,_,e,rfl⟩
  exact ⟨_,travel_in _ p,(congrFun (travel_idem c e) x).symm⟩

theorem periodic_separate (c : Continuous T) (h : periodicTogether T K) :
    separateOn T K := by
  intro f u y b z d v
  rcases lift_time u with rfl|⟨p,rfl⟩
  · exact v
  obtain ⟨L,l,g⟩ := Inside.choose_minimal (Inside.full_image p).1
  obtain ⟨q,a,e⟩ := common_fixer.mp h _ g
  obtain ⟨r,rfl⟩ := l a
  have t : travel T (r+p) y = travel T (r+p) z := by
    rw [travel_add c,comp_apply,comp_apply,v]
  exact (e y b).symm.trans (t.trans (e z d))

theorem dense_witness (c : Continuous T) (h : tightInspection T x K) :
    ∃ Y ⊆ K, closure Y = K ∧ separateOn T Y ∧
      (∀ y ∈ Y, meetAt T x y) ∧ periodicTogether T Y ∧ escorts T x Y := by
  obtain ⟨R,v,rfl⟩ := equality_minimal c h
  exact ⟨_,subset_closure,rfl,periodic_separate c (selected_together c v),
    selected_near c,selected_together c v,selected_escorts c v⟩

theorem removes_all_distal (c : Continuous T) (h : Chorus.carries T x K) :
    ∃ J ⊆ closure {y ∈ K | meetAt T x y}, J ⊆ K ∧ IsClosed J ∧ inspections T x J J := by
  have i := finite_parties c (fun _ a => exact_land c h a)
  obtain ⟨R,v,b⟩ := inside_minimal c h.1 i
  refine ⟨_,closure_mono ?_,b,isClosed_closure,actual_inspections c v⟩
  exact fun y a => ⟨b (subset_closure a),selected_near c y a⟩
end
end Lens

#print axioms Lens.inside_minimal
#print axioms Lens.equality_minimal
#print axioms Lens.selected_near
#print axioms Lens.periodic_separate
#print axioms Lens.dense_witness
#print axioms Lens.removes_all_distal
