import OpenVisits
import OneRightIdeal
import Rectangles
/-! The strong centrality test for an open target needs only its closure and the proximity condition. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem every_left_of_right {S : Inside.Days} (h : Inside.RightSide.hyper S) :
    Inside.Strong S := by
  obtain ⟨M,w,g⟩ := h
  intro L v
  obtain ⟨p,b,l,e⟩ := ideal_cross w v
  exact ⟨p,l,e,g _ b e⟩

theorem returns_strong (h : A ∈ central) : Inside.Strong (positiveDates A) :=
  every_left_of_right (returns_hyper h)

theorem limit_of_visit (h : positiveDates (Diary T x U) ∈ p) :
    travel T p x ∈ closure U :=
  isClosed_closure.mem_of_tendsto (travel_at T p x)
    (eventually_of_mem h fun _ a => subset_closure a.2)

theorem strong_open (c : Continuous T) (m : Minimal T) (o : IsOpen U) :
    Inside.Strong (positiveDates (Diary T x U)) ↔ escorts T x (closure U) := by
  constructor
  · intro h
    apply escorts_by_left c
    intro M v
    obtain ⟨p,b,e,w⟩ := h M v
    exact ⟨_,limit_of_visit w,coincidesOn_left c v b (congrFun (travel_idem c e) x).symm⟩
  intro h M v
  obtain ⟨y,l,r⟩ := escorts_left c h v
  obtain ⟨p,b,e,f⟩ := returns_strong (closure_witness c m o l) M v
  exact ⟨p,b,e,(open_coincidence c m o v b (r p b)).mpr f⟩
end
end Lens

#print axioms Lens.every_left_of_right
#print axioms Lens.returns_strong
#print axioms Lens.limit_of_visit
#print axioms Lens.strong_open
