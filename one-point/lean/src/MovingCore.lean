import TravellingSet
/-! In the open case, the intrinsic chain makes its closed limit return from above. The only remaining condition is syndetic proximity to this moving set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X} {x y z : X} {K J U V : Set X}
variable {P : ℕ → Set X} {ε δ : ℝ} {n b t : ℕ}

theorem core_closed (P : ℕ → Set X) : IsClosed (coreOf P) :=
  isClosed_iInter fun _ => isClosed_closure

theorem recurring_core (c : Continuous T) (h : recurringChain T U P) :
    recursAbove T (coreOf P) := by
  intro V o w
  obtain ⟨i,l⟩ := around_core h.2.1 o w
  apply (h.2.2.2 i).weaken
  rintro t ⟨a,b⟩
  exact ⟨a,fun _ g => l (b.closure (c.iterate t) (mem_iInter.mp g _))⟩

theorem near_open (c : Continuous T) (m : Minimal T) (o : IsOpen U) :
    Diary T x U ∈ central ↔ ∃ P, recurringChain T U P ∧ travelsNear T x (coreOf P) := by
  rw [open_chain_test c m o]
  refine ⟨?_,?_⟩
  · rintro ⟨P,h,b⟩
    exact ⟨P,h,follows ((assigned_test c).mpr b)⟩
  rintro ⟨P,h,b⟩
  exact ⟨P,h,carries_escorts c (travel_carries c (core_closed P) (recurring_core c h) b)⟩

theorem near_clopen_test (c : Continuous T) (o : IsClopen U) :
    Diary T x U ∈ central ↔
      ∃ K ⊆ U, IsClosed K ∧ recursAbove T K ∧ travelsNear T x K := by
  rw [Chorus.target c o]
  simp only [Chorus.found,moving_test c]
end
end Lens

#print axioms Lens.core_closed
#print axioms Lens.recurring_core
#print axioms Lens.near_open
#print axioms Lens.near_clopen_test
