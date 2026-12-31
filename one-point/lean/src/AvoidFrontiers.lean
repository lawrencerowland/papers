import ObservationTest
import ScarceBoundary
import SyndeticDates
/-! Each member of any ultrafilter in a minimal left ideal is piecewise syndetic. Visits to an open set and to its closure agree in each such ultrafilter. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem ideal_large (v : Inside.minimalLeft L) (h : p ∈ L) (a : positiveDates A ∈ p) :
    PS A := by
  by_contra e
  let D (i : ℕ+) := {t : ℕ+ | t.val+i.val ∉ A}
  have u (F : Finset ℕ+) : ∃ q ∈ L, ∀ i ∈ F, D i ∈ q := by
    let d := F.sup PNat.val
    obtain ⟨q,b,m⟩ := (often_ideals (A:={t | 0 < t ∧ ∀ i ≤ d, t+i ∉ A})).mp
      (quiet_iff.mp e d) L v
    exact ⟨q,b,fun _ l => Filter.mem_of_superset m fun _ w => w.2 _ (Finset.le_sup l)⟩
  obtain ⟨q,b,g⟩ := one_left v D u
  rw [←Inside.fill v b] at h
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,l⟩ := Filter.nonempty_of_mem (Inside.convention.mp a)
  obtain ⟨t,j,z⟩ := Filter.nonempty_of_mem (inter_mem l (g s))
  apply z
  rw [Nat.add_comm]
  exact j

theorem away_frontier (c : Continuous T) (m : Minimal T) (o : IsOpen U) (x : X)
    (v : Inside.minimalLeft L) (h : p ∈ L) :
    ∀ᶠ t : ℕ+ in p, T^[t.val] x ∉ frontier U := by
  have a : positiveDates (Diary T x (frontier U)) ∉ p :=
    fun b => frontier_scarce c m o x (ideal_large v h b)
  exact eventually_of_mem (Ultrafilter.compl_mem_iff_not_mem.mpr a)
    fun t w u => w ⟨t.property,u⟩

theorem closed_diary (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : Inside.minimalLeft L) (h : p ∈ L) :
    positiveDates (Diary T x (closure U)) ∈ p ↔ positiveDates (Diary T x U) ∈ p := by
  refine ⟨fun b => ?_,fun b => Filter.mem_of_superset b fun _ w => ⟨w.1,subset_closure w.2⟩⟩
  have r := away_frontier c m o x v h
  rw [o.frontier_eq] at r
  exact Filter.mem_of_superset (inter_mem b r) fun _ w =>
    ⟨w.1.1,by_contra fun g => w.2 ⟨w.1.2,g⟩⟩
end
end Lens

#print axioms Lens.ideal_large
#print axioms Lens.away_frontier
#print axioms Lens.closed_diary
