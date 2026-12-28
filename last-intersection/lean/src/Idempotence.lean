import InBothDirections
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
open TopologicalSpace Topology
variable {y : Tape}

/- Direct definition by pointwise recurrence in minimal systems. -/
def dcT : Set (Set ℕ+) :=
  {D | ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (T : X → X), Continuous T → Minimal T →
      ∀ x O, IsOpen O → x ∈ O → ∃ i ∈ D, T^[i.val] x ∈ O}

def dcPS : Set (Set ℕ+) := {A | ∃ B ∈ dcS, ∃ D ∈ dcT, A = B ∩ D}

theorem recurrence_dual : dcT = dual dcS := by
  ext A
  constructor
  · rintro g B ⟨X,top,comp,met,T,c,a,x,O,p,v,h⟩
    obtain ⟨i,d,e⟩ := @g X top comp met T c a x O p v
    exact ⟨i,d,h e⟩
  intro g X top comp met T c a x O p v
  exact g _ ⟨X,top,comp,met,T,c,a,x,O,p,v,Subset.rfl⟩

theorem identify : dcPS = crossed dcS := by
  unfold dcPS
  rw [recurrence_dual]
  rfl

/- Glasscock and Le, Question 7.6. -/
theorem idempotent : dcPS ⊆ plus dcPS dcPS := by
  rw [identify,characterize]
  exact idempotent_words

theorem shifts (h : A ∈ dcPS) :
    {n : ℕ+ | {t : ℕ+ | n+t ∈ A} ∈ dcPS} ∈ dcPS := idempotent h

theorem preserves_double :
    plus (preserves dcS) (preserves dcS) ⊆ preserves dcS := by
  rw [characterize]
  exact inclusion natural_conditions

end Feedback

#print axioms Feedback.recurrence_dual
#print axioms Feedback.identify
#print axioms Feedback.idempotent
#print axioms Feedback.shifts
#print axioms Feedback.preserves_double
