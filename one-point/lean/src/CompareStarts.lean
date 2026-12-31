import Agreement
/-! All choices of dates and open questions distinguish starting points precisely up to single-mark exchange. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem returning_enough (h : ∀ V, IsOpen V → y ∈ V →
    observes T x V (Diary T y V)) : Chorus.carries T x {y} := by
  refine ⟨isClosed_singleton,singleton_nonempty _,fun V o s => ?_⟩
  obtain ⟨Y,q,r,_,S,g,p,z,E,b,k,j⟩ := h V o (s (mem_singleton _))
  apply (bounded p g z b ⟨z,k⟩).weaken
  intro i v
  have f := j i v.1 v.2
  exact ⟨v.1,f.1.2,by rintro _ rfl;exact f.2.2⟩

theorem selected_starts (c : Continuous T) (m : Minimal T) :
    Chorus.carries T x {y} ↔
      ∀ U, IsOpen U → ∀ A, observes T y U A → observes T x U A := by
  refine ⟨fun h _ o A => (same_selected c m o h A).mpr,?_⟩
  exact fun h => returning_enough fun V o e => h V o _
    (observes_self c m o o (subset_closure e) e)

theorem same_questions (c : Continuous T) (m : Minimal T) :
    (∀ U, IsOpen U → ∀ A, observes T y U A ↔ observes T x U A) ↔
      ∀ K, Chorus.carries T x K ↔ Chorus.carries T y K := by
  rw [← identical_plans c m]
  exact ⟨fun h => (selected_starts c m).mpr fun U o A => (h U o A).mp,
    fun h U o A => (same_selected c m o h A).symm⟩

theorem same_by_returning (c : Continuous T) (m : Minimal T) :
    Chorus.carries T x {y} ↔ ∀ V, IsOpen V → y ∈ V →
      observes T x V (Diary T y V) := by
  refine ⟨fun h V o e => (selected_starts c m).mp h V o _
    (observes_self c m o o (subset_closure e) e),returning_enough⟩
end
end Lens

#print axioms Lens.returning_enough
#print axioms Lens.selected_starts
#print axioms Lens.same_questions
#print axioms Lens.same_by_returning
