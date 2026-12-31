import OpenInspections
import OpenRight
import RightTranslations
/-! The closed subsemigroup condition is exactly the existence of a compact plan passing finite inspections from inside an open target. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem sends_compose (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : Inside.minimalLeft L) (b : p ∈ L) (h : p ∈ sendsInside T x K U)
    (w : q ∈ sendsInside T x K U) : p+q ∈ sendsInside T x K U := by
  intro y a
  have t := h _ (mem_insert_of_mem x (w y a).1)
  exact ⟨by rw [travel_add c];exact t.1,(visits_after c m o v b q).mpr t.2⟩

theorem inside_forces_closed (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (w : IsClosed K) (h : inspectsFromInside T x K U) :
    ∃ M ⊆ sendsInside T x K U, cutsLeft M :=
  close_minimal_members (sends_closed T x U w) ((send_test w).mp h)
    (fun _ v _ b u _ a => sends_compose c m o v b u a)

theorem closed_open_test (c : Continuous T) (m : Minimal T) (o : IsOpen U) :
    throughClosed (positiveDates (Diary T x U)) ↔
      ∃ K ⊆ closure U, IsClosed K ∧ inspectsFromInside T x K U := by
  constructor
  · rintro ⟨S,w,u⟩
    let K := (fun p => travel T p x) '' S
    have b : IsClosed K :=
      (w.1.isCompact.image ((continuous_apply x).comp (travel_cont T))).isClosed
    refine ⟨K,image_subset_iff.mpr (fun p a => limit_of_visit (u p a)),b,(send_test b).mpr ?_⟩
    intro M v
    obtain ⟨p,a,l⟩ := w.2.2 M v
    refine ⟨p,l,?_⟩
    rintro y (rfl|⟨q,g,rfl⟩)
    · exact ⟨mem_image_of_mem _ a,u p a⟩
    exact ⟨⟨p+q,w.2.1 _ a _ g,congrFun (travel_add c p q) _⟩,
      (visits_after c m o v l q).mp (u _ (w.2.1 _ a _ g))⟩
  rintro ⟨K,_,w,h⟩
  obtain ⟨M,g,b⟩ := inside_forces_closed c m o w h
  exact ⟨M,b,fun _ v => (g v x (mem_insert _ _)).2⟩

theorem finite_inner_set (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (w : IsClosed K) (h : inspectsFromInside T x K U) :
    ∃ R, Inside.RightSide.minimalRight R ∧ rightMarks T x R ⊆ K ∧
      ∀ p ∈ R, p+p=p → positiveDates (Diary T x U) ∈ p := by
  obtain ⟨M,g,b⟩ := inside_forces_closed c m o w h
  obtain ⟨R,v,d⟩ := has_rectangle b
  refine ⟨R,v,?_,fun p a e => (g (d _ a e) x (mem_insert _ _)).2⟩
  rintro _ ⟨p,a,e,rfl⟩
  exact (g (d _ a e) x (mem_insert _ _)).1
end
end Lens

#print axioms Lens.sends_compose
#print axioms Lens.inside_forces_closed
#print axioms Lens.closed_open_test
#print axioms Lens.finite_inner_set
