import AlmostPeriodicSets
import Rectangles
/-! A geometric test for membership in all idempotents of one minimal right ideal. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

def rightMarks (T : X → X) (x : X) (R : Set Inside.Beta) :=
  {y | ∃ p ∈ R, p+p=p ∧ travel T p x = y}

theorem selected_escorts (c : Continuous T) (w : Inside.RightSide.minimalRight R) :
    escorts T x (rightMarks T x R) := by
  apply escorts_by_left c
  intro M v
  obtain ⟨p,b,l,e⟩ := ideal_cross w v
  exact ⟨_,⟨p,b,e,rfl⟩,coincidesOn_left c v l (congrFun (travel_idem c e) x).symm⟩

theorem selected_agree (c : Continuous T) (w : Inside.RightSide.minimalRight R)
    (b : p ∈ R) (e : p+p=p) : agrees T p (rightMarks T x R) := by
  rintro _ ⟨q,d,_,rfl⟩
  exact (congrFun (travel_add c p q).symm x).trans (by rw [left_unit w b e d])

theorem selected_together (c : Continuous T) (w : Inside.RightSide.minimalRight R) :
    periodicTogether T (rightMarks T x R) := by
  apply common_fixer.mpr
  intro M v
  obtain ⟨p,b,l,e⟩ := ideal_cross w v
  exact ⟨p,l,selected_agree c w b e⟩

theorem periodic_right (c : Continuous T) (h : periodicTogether T K) :
    ∃ R, Inside.RightSide.minimalRight R ∧ ∀ p ∈ R, p+p=p → agrees T p K := by
  obtain ⟨M,_,v⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,b,e,f⟩ := fixes_together c h v
  refine ⟨_,Inside.RightSide.from_left v b e,fun q l a y u => ?_⟩
  calc
    travel T q y = travel T q (travel T p y) := congrArg _ (f y u).symm
    _ = travel T (q+p) y := congrFun (travel_add c q p).symm _
    _ = y := by rw [same_right v b e l a,f _ u]

theorem select_inside (c : Continuous T) (h : periodicTogether T K) (a : escorts T x K) :
    ∃ R, Inside.RightSide.minimalRight R ∧ rightMarks T x R ⊆ K := by
  obtain ⟨M,w,f⟩ := periodic_right c h
  refine ⟨M,w,?_⟩
  rintro _ ⟨p,b,e,rfl⟩
  obtain ⟨L,v,l⟩ := left_extension w b
  obtain ⟨y,u,r⟩ := escorts_left c a v
  rw [r _ l,f _ b e y u]
  exact u

theorem right_together (c : Continuous T) (o : IsClopen U) :
    Inside.RightSide.hyper (positiveDates (Diary T x U)) ↔
      ∃ K ⊆ U, periodicTogether T K ∧ escorts T x K := by
  constructor
  · rintro ⟨M,w,h⟩
    refine ⟨_,?_,selected_together c w,selected_escorts c w⟩
    rintro _ ⟨p,b,e,rfl⟩
    exact (travel_days o).mp (h _ b e)
  rintro ⟨K,d,h,a⟩
  obtain ⟨M,w,f⟩ := select_inside c h a
  exact ⟨M,w,fun p b e => (travel_days o).mpr (d (f ⟨p,b,e,rfl⟩))⟩
end
end Lens

#print axioms Lens.selected_escorts
#print axioms Lens.selected_agree
#print axioms Lens.selected_together
#print axioms Lens.periodic_right
#print axioms Lens.select_inside
#print axioms Lens.right_together
