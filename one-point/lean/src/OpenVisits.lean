import AvoidFrontiers
import EveryView
/-! Sums at an open target can be read by successive points whenever the outer ultrafilter is in a minimal left ideal. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem visits_after (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : Inside.minimalLeft L) (h : p ∈ L) (q : Inside.Beta) :
    positiveDates (Diary T x U) ∈ p+q ↔
      positiveDates (Diary T (travel T q x) U) ∈ p := by
  have r (s : ℕ+) :
      Tendsto (fun t : ℕ+ => T^[(s+t).val] x) (q : Filter ℕ+)
        (𝓝 (T^[s.val] (travel T q x))) := by
    simpa only [PNat.add_coe,iterate_add_apply,Function.comp_def] using
      ((c.iterate s.val).tendsto _).comp (travel_at T q x)
  rw [Inside.convention]
  constructor
  · intro b
    apply (closed_diary c m o v h).mp
    exact Filter.mem_of_superset b fun s w => ⟨s.property,
      isClosed_closure.mem_of_tendsto (r s)
        (eventually_of_mem w fun t a => subset_closure a.2)⟩
  intro b
  refine Filter.mem_of_superset b fun s w => ?_
  exact Filter.mem_of_superset ((r s) (o.mem_nhds w.2))
    fun t a => ⟨(s+t).property,a⟩

theorem open_coincidence (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : Inside.minimalLeft L) (h : p ∈ L) (w : travel T p x = travel T p y) :
    positiveDates (Diary T x U) ∈ p ↔ positiveDates (Diary T y U) ∈ p := by
  obtain ⟨q,d,_,r⟩ := Inside.RightSide.fix_right v h v
  conv_lhs => rw [←r]
  conv_rhs => rw [←r]
  rw [visits_after c m o v d,visits_after c m o v d,w]

theorem relies_on_mark (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : Inside.minimalLeft L) (h : p ∈ L)
    (w : travel T p x = travel T p y) (b : positiveDates (Diary T y (closure U)) ∈ p) :
    positiveDates (Diary T x U) ∈ p :=
  (open_coincidence c m o v h w).mpr ((closed_diary c m o v h).mp b)
end
end Lens

#print axioms Lens.visits_after
#print axioms Lens.open_coincidence
#print axioms Lens.relies_on_mark
