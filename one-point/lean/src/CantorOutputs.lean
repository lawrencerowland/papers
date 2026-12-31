import Narrowing
/-! A self-contained construction of the Hausdorff-Alexandroff continuous surjection in the precise binary alphabet used here. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [Nonempty X] [CompactSpace X] {n : ℕ} {x y : X}

theorem fine_covers {ε : ℝ} (s : 0 < ε) : ∃ n, unitRadius n + unitRadius n < ε := by
  obtain ⟨n,h⟩ := exists_nat_one_div_lt (half_pos s)
  exact ⟨n,(add_lt_add h h).trans_eq (add_halves ε)⟩

theorem maps_onto (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] :
    ∃ c : Hue → X, Continuous c ∧ Surjective c := by
  have f (u : Hue) : (⋂ n, narrow X u n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (smaller_step X u) (fun n => (narrowed X u n).2) isCompact_univ
      (fun n => (narrowed X u n).1)
  choose c d using f
  have r (u : Hue) (n : ℕ) : c u ∈ narrow X u n := mem_iInter.mp (d u) n
  refine ⟨c,Metric.continuous_iff'.mpr ?_,?_⟩
  · intro u ε h
    obtain ⟨n,b⟩ := fine_covers h
    filter_upwards [stable_step X u (n+1)] with v p
    exact (close_step (p ▸ r v (n+1)) (r u _)).trans_lt b
  · intro x
    choose g e using selection x
    obtain ⟨u,l⟩ := prescribed_balls g
    have a (n) : x ∈ closedBall (whichBall X n u).val (unitRadius n) := by
      rw [l];exact e n
    refine ⟨u,eq_of_forall_dist_le fun ε h => ?_⟩
    obtain ⟨n,b⟩ := fine_covers h
    exact (close_step (r u _) (retains a (n+1))).trans b.le
end
end Lens

#print axioms Lens.fine_covers
#print axioms Lens.maps_onto
