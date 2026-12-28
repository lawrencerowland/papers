import Grooves.Flat
import Grooves.TrackClock
import Climb.Recover
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem close_distance (N : Ruler) (he : 12*A.β ≤ e) :
    fitsR N (A.mapH B) (N.step P Q+e) 400 := by
  have hp : 0 < N.diag+e/2 := by linarith [N.diag_range.1,A.bp]
  apply A.by_clock B (fun x => (N.diag+e/2)*(x+1)) (by fun_prop)
  · intro x _ y _ h
    exact mul_lt_mul_of_pos_left (by linarith) hp
  · norm_num
  · rw [base_distance];ring
  intro x hx y hy hxy
  rw [N.step_comm]
  change N.norm (y-x) (A.ordinate y-A.ordinate x) ≤ _
  have hn := diagonal_charge (sub_nonneg.mpr hxy) (b:=A.ordinate y-A.ordinate x) N
  linarith [A.bend hx hy hxy,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy)]

theorem forward (hx : x ∈ reach) (hy : y ∈ reach) (hxy : x ≤ y) :
    A.ordinate x ≤ A.ordinate y := by
  have h := (abs_le.mp (A.bend hx hy hxy)).1
  linarith [mul_le_mul_of_nonneg_right A.small (sub_nonneg.mpr hxy)]

theorem exact_distance (he : 6*A.β ≤ e) (hf : N.norm (1+e) (1-e) = N.diag) :
    fitsR N (A.mapH B) (N.step P Q) 400 := by
  have hp : 0 < N.diag := by linarith [N.diag_range.1]
  have hu : 0 < e := by linarith [A.bp]
  apply A.by_clock B (fun x => N.diag*((x+A.ordinate x+2)/2)) (by fun_prop)
  · intro x hx y hy h
    exact mul_lt_mul_of_pos_left (by linarith [A.forward hx hy h.le]) hp
  · rw [A.ord_first];ring
  · rw [A.ord_last,base_distance];ring
  intro x hx y hy hxy
  have hb : |(y-x)-(A.ordinate y-A.ordinate x)| ≤ e*((y-x)+(A.ordinate y-A.ordinate x)) := by
    rw [abs_sub_comm]
    apply (A.bend hx hy hxy).trans
    exact mul_le_mul he (by linarith [A.forward hx hy hxy]) (sub_nonneg.mpr hxy) hu.le
  rw [N.step_comm]
  change N.norm (y-x) (A.ordinate y-A.ordinate x) ≤ _
  exact (flat_sector hu hf hb).trans (le_of_eq (by ring))

theorem known (N : Ruler) : ∃ d, fitsR N (A.mapH B) d 400 :=
  ⟨_,A.close_distance B N le_rfl⟩

theorem feasible (N : Ruler) (b : ℝ) : (∃ d, fitsR N (A.mapH B) d b) ↔ 400 ≤ b := by
  constructor
  · rintro ⟨d,T,hT⟩
    obtain ⟨t,ht,he⟩ := cross_middle T
    have k := cost_at (A.admissible B) hT ht
    rw [show T.go t = (0,(T.go t).2) from Prod.ext he rfl] at k
    linarith [A.mid_le B (T.go t).2]
  intro hh
  obtain ⟨d,hD⟩ := A.known B N
  exact ⟨d,legible.bigger hD hh⟩

theorem full_record (he : 6*A.β ≤ e) (hf : N.norm (1+e) (1-e) = N.diag) (d b : ℝ) :
    fitsR N (A.mapH B) d b ↔ N.step P Q ≤ d ∧ 400 ≤ b :=
  ⟨fun h => ⟨fits_distance h,(A.feasible B N b).mp ⟨d,h⟩⟩,
   fun h => wait_until (A.exact_distance B he hf) h.1 h.2⟩

end Tilt

end Sharp
end Grooves
