import Grooves.TiltForced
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

def warp (x : ℝ) := min (1-x^2) (3*x^2)
def ordinate (x : ℝ) := x+A.β*warp x
def track (x : ℝ) : Plane := (x,A.ordinate x)
def level (x : ℝ) := crown x-(A.β*warp x)^2
def reach := Icc (-1:ℝ) 1

theorem sq_le (h : x ∈ reach) : x^2 ≤ 1 := by nlinarith [h.1,h.2]
theorem warp_bounds (h : x ∈ reach) : warp x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (sub_nonneg.mpr (sq_le h)) (by positivity),
    (min_le_left _ _).trans (sub_le_self _ (sq_nonneg _))⟩

theorem top (h : x ∈ reach) : |A.ordinate x| ≤ 1.6 := by
  have hb := mul_le_of_le_one_right A.bp.le (warp_bounds h).2
  have hz := mul_nonneg A.bp.le (warp_bounds h).1
  rw [ordinate,abs_le]
  constructor <;> linarith [A.small,h.1,h.2]
theorem inside (h : x ∈ reach) : A.track x ∈ frame := by
  rw [← square_eq]
  have hz := abs_le.mp (A.top h)
  change x ∈ strip ∧ A.ordinate x ∈ strip
  constructor <;> constructor <;> linarith [hz.1,hz.2,h.1,h.2]
theorem starts : A.track (-1) = P := by norm_num [track,ordinate,warp,P]
theorem stops : A.track 1 = Q := by norm_num [track,ordinate,warp,Q]

theorem track_clear (h : x ∈ reach) : A.cut B (A.track x) = 0 := by
  have hs := sq_le h
  have he : offset x (A.ordinate x) = A.β*warp x := by
    rw [offset,axis_id (by linarith),ordinate,add_sub_cancel_left]
  rcases le_total (x^2) (1/4) with hq|hq
  · apply A.cut_off B
    unfold r2
    nlinarith [sq_nonneg (offset x (A.ordinate x))]
  have hw : warp x = 1-x^2 := min_eq_left (by linarith)
  rw [hw] at he
  rcases hs.eq_or_lt with hx|hx
  · have hh : r2 x (A.ordinate x) ≤ 1/200 := by rw [r2,he,hx];norm_num
    simp only [cut,track,B.low _ hh,zero_mul]
  let r := (1-x^2)/(-A.fan.c 0)
  have hr : 0 < r := div_pos (by linarith) (neg_pos.mpr A.neg)
  have hh : r*(-A.fan.c 0) = 1-x^2 := div_mul_cancel₀ _ (neg_ne_zero.mpr A.neg.ne)
  have hu : probe (A.track x) = r • A.fan.tip 0 := by
    refine Prod.ext ?_ ?_
    · change x^2-1=r*A.fan.c 0
      linarith
    change offset x (A.ordinate x) = r*√(1-A.fan.c 0^2)
    rw [he,← A.eq,← hh]
    ring
  rw [cut,hu,dir_scaled (A.fan.tip_unit A.fan.positive) hr,A.fan.tip_full A.fan.positive,
    sub_self,mul_zero]

theorem track_level (h : x ∈ reach) : A.mapH B (A.track x) = A.level x := by
  have hc := A.track_clear B h
  unfold track at hc ⊢
  rw [A.uncut B (by rw [abs_le];constructor <;> linarith [h.1,h.2]) (A.top h),hc,sub_zero,
    bare,offset,axis_id (by linarith [sq_le h]),ordinate,add_sub_cancel_left,level]

theorem level_even (x : ℝ) : A.level (-x) = A.level x := by
  simp [level,crown,warp,centre_odd]
theorem level_mid : A.level 0 = 400 := by norm_num [level,crown,centre_zero,warp]
theorem level_start : A.level (-1) = 800 := by
  norm_num [level,crown,centre_left (x:=-1) (by norm_num),warp]

end Tilt

end Sharp
end Grooves
