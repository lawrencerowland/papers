import IntrinsicChain
import OpenRight
import OpenStrong
import SharedTolerance
/-! Three open-target tests with the same approximation requirement. Only the permitted matching sets change. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}
variable {P : ℕ → Set X}

theorem restore_route (c : Continuous T) (m : Minimal T)
    (w : recurringChain T U P) (h : escorts T x (coreOf P)) (i : ℕ) :
    Often (fun t => t ∈ Chorus.route T x P i) := by
  apply (often_ideals (A:=Chorus.route T x P i)).mpr
  intro M v
  obtain ⟨p,b,r⟩ := (often_ideals (A:=comesBack T P i)).mp (w.2.2.2 i) _ v
  obtain ⟨y,a,f⟩ := escorts_left c h v
  have d : positiveDates (Diary T y (closure (P i))) ∈ p := by
    apply Filter.mem_of_superset r
    intro t l
    exact ⟨t.property,l.2.closure (c.iterate _) (mem_iInter.mp a _)⟩
  have u := relies_on_mark c m (w.2.2.1 i) v b (f _ b) d
  exact ⟨p,b,Filter.mem_of_superset (inter_mem u r)
    fun t l => ⟨t.property,l.1.2,l.2.2⟩⟩

theorem open_chain_test (c : Continuous T) (m : Minimal T) (o : IsOpen U) :
    Diary T x U ∈ central ↔ ∃ P, recurringChain T U P ∧ escorts T x (coreOf P) := by
  refine ⟨chain_from_diary c o,?_⟩
  rintro ⟨P,w,h⟩
  exact Chorus.open_sufficient ⟨P,w.1,w.2.1,w.2.2.1,restore_route c m w h⟩

section
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] {S : Y → Y} {V : Set Y} {z : Y}

theorem three_open_tests (c : Continuous S) (m : Minimal S) (o : IsOpen V) :
    (Inside.Strong (positiveDates (Diary S z V)) ↔ individualRadii S z (closure V)) ∧
    (Inside.RightSide.hyper (positiveDates (Diary S z V)) ↔
      ∃ K ⊆ closure V, insideTogether S K V ∧ individualRadii S z K) ∧
    (Diary S z V ∈ central ↔ ∃ D, recurringChain S V D ∧ individualRadii S z (coreOf D)) := by
  simp only [strong_open c m o,right_open c m o,open_chain_test c m o,assigned_test c,
    and_self_iff]

theorem three_clopen_tests (c : Continuous S) (m : Minimal S) (o : IsClopen V) :
    (Inside.Strong (positiveDates (Diary S z V)) ↔ individualRadii S z V) ∧
    (Inside.RightSide.hyper (positiveDates (Diary S z V)) ↔
      ∃ K ⊆ V, periodicTogether S K ∧ individualRadii S z K) ∧
    (Diary S z V ∈ central ↔ ∃ K ⊆ V, IsClosed K ∧ recursAbove S K ∧ individualRadii S z K) := by
  rw [strong_escorts c m o,right_together c o,Chorus.target c o]
  simp only [Chorus.found,two_requirements c,assigned_test c,and_self_iff]

end
end
end Lens

#print axioms Lens.restore_route
#print axioms Lens.open_chain_test
#print axioms Lens.three_open_tests
#print axioms Lens.three_clopen_tests
