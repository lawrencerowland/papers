import ReadingPhase
/-! A permitted delay gives every observation at phase zero as a delayed observation of another point of the same phase. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {T : X → X} {x y z : X}
variable {K V U : Set X} {n m k t : ℕ}
variable {d e : ℕ}
variable {Y : Type} [TopologicalSpace Y] {f : X → Y}

theorem phase_inverse [CompactSpace X] [T2Space X] [T2Space Y] (c : Continuous T)
    (a : Minimal T) (u : Continuous f) (p : 0 < d) (w : returnsAt T f x d t)
    (v : y ∈ powerFibre T x d) :
    ∃ z ∈ powerFibre T x d, reportAt T f (T^[t] z) = reportAt T f y := by
  obtain ⟨b,h,e⟩ := w
  have sub : powerFibre T b d ⊆ reportAt T f ⁻¹' ((reportAt T f ∘ T^[t]) '' powerFibre T x d) := by
    refine closure_minimal ?_ (((power_closed _ _ _).isCompact.image
      ((report_cont c u).comp (c.iterate _))).isClosed.preimage (report_cont c u))
    rintro _ ⟨i,l,rfl⟩
    refine ⟨_,power_shift c l (power_start T x d),?_⟩
    dsimp only [comp_apply]
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]
    exact (report_future e i).symm
  exact sub (power_incl c (power_back c a p h) v)

theorem power_onto [CompactSpace X] [T2Space X] (c : Continuous T) (a : Minimal T)
    (p : 0 < d) (v : y ∈ powerFibre T x d) :
    ∃ z ∈ powerFibre T x d, T^[d] z = y := by
  obtain ⟨z,h,e⟩ := phase_inverse c a (continuous_id (X:=X)) p
    (returns_multiple T id x (dvd_refl d)) v
  exact ⟨z,h,congrFun e 0⟩

end
end Lens

#print axioms Lens.phase_inverse
#print axioms Lens.power_onto
