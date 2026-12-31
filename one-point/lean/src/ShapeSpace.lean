import Mathlib.Topology.MetricSpace.Closeds
import TeamReturns
import Submachine
/-! The compact space of shapes, the continuous map on it and the closed membership relation. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
variable {x a : X} {U V K : Set X} {n : ℕ} {J L : NonemptyCompacts X}

def sendShape (c : Continuous T) (J : NonemptyCompacts X) : NonemptyCompacts X :=
  ⟨⟨_,J.isCompact.image c⟩,J.nonempty.image T⟩

theorem shape_iterate (c : Continuous T) (J : NonemptyCompacts X) (n : ℕ) :
    ((sendShape c)^[n] J : Set X) = T^[n] '' (J : Set X) := by
  induction n with
  | zero => exact (image_id _).symm
  | succ n ih =>
    rw [iterate_succ_apply']
    change T '' ((sendShape c)^[n] J : Set X) = _
    rw [ih,image_image]
    exact congrArg (fun f => f '' (J : Set X)) (funext fun x => (iterate_succ_apply' T n x).symm)

theorem neighbour_mark {δ : ℝ} (s : dist J L < δ) (h : a ∈ (J : Set X)) :
    ∃ b ∈ (L : Set X), dist a b < δ :=
  exists_dist_lt_of_hausdorffDist_lt h s
    (hausdorffEdist_ne_top_of_nonempty_of_bounded J.nonempty L.nonempty
      J.isCompact.isBounded L.isCompact.isBounded)

theorem send_cont (c : Continuous T) : Continuous (sendShape c) := by
  apply Metric.continuous_iff.mpr
  intro J ε e
  have a := half_pos e
  obtain ⟨δ,d,w⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) (ε/2) a
  refine ⟨δ,d,fun L s => lt_of_le_of_lt
    (hausdorffDist_le_of_mem_dist a.le ?_ ?_) (half_lt_self e)⟩
  · rintro _ ⟨z,b,rfl⟩
    obtain ⟨y,f,h⟩ := neighbour_mark s b
    exact ⟨T y,mem_image_of_mem _ f,(w h).le⟩
  rintro _ ⟨z,b,rfl⟩
  obtain ⟨y,f,h⟩ := neighbour_mark (show dist J L < δ by rw [dist_comm];exact s) b
  exact ⟨T y,mem_image_of_mem _ f,(w h).le⟩

theorem mark_closed (X : Type) [MetricSpace X] :
    IsClosed {z : X × NonemptyCompacts X | z.1 ∈ (z.2 : Set X)} := by
  have e : {z : X × NonemptyCompacts X | z.1 ∈ (z.2 : Set X)} =
      {z : X × NonemptyCompacts X | infDist z.1 (z.2 : Set X) = 0} :=
    Set.ext fun z => z.2.isCompact.isClosed.mem_iff_infDist_zero z.2.nonempty
  rw [e]
  exact isClosed_eq lipschitz_infDist.continuous continuous_const
end
end Lens

#print axioms Lens.shape_iterate
#print axioms Lens.neighbour_mark
#print axioms Lens.send_cont
#print axioms Lens.mark_closed
