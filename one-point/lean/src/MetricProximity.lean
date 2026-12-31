import PairOnPanel
/-! Proximity and distality read directly from distances, using only nonnegative iterates. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [MetricSpace X] [CompactSpace X] {T p q : X → X} {x y z : X} {K V : Set X}

theorem meet_dist : meetAt T x y ↔ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, dist (T^[n] x) (T^[n] y) < ε := by
  let d := fun p : X → X => dist (p x) (p y)
  have c : Continuous d := (continuous_apply x).dist (continuous_apply y)
  constructor
  · rintro ⟨p,s,l⟩ ε h
    have e : d p < ε := by simpa [d,l] using h
    obtain ⟨_,v,n,rfl⟩ := mem_closure_iff.mp s _ (isOpen_lt c continuous_const) e
    exact ⟨n,v⟩
  · intro a
    obtain ⟨p,b,m⟩ := (envelope_compact T).exists_isMinOn ⟨_,time_in _ 0⟩ c.continuousOn
    refine ⟨p,b,?_⟩
    by_contra h
    obtain ⟨n,v⟩ := a _ (dist_pos.mpr h)
    exact v.not_le (m (time_in _ n))

theorem distal_dist : separateOn T K ↔
    ∀ y ∈ K, ∀ z ∈ K, y ≠ z → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, ε ≤ dist (T^[n] y) (T^[n] z) := by
  constructor
  · intro d y a z b e
    by_contra! h
    obtain ⟨p,s,l⟩ := meet_dist.mpr h
    exact e (d p s a b l)
  · intro d p s y a z b l
    by_contra e
    obtain ⟨ε,h,u⟩ := d y a z b e
    obtain ⟨n,v⟩ := (meet_dist (T:=T) (x:=y) (y:=z)).mp ⟨p,s,l⟩ ε h
    exact v.not_le (u n)
end
end Lens

#print axioms Lens.meet_dist
#print axioms Lens.distal_dist
