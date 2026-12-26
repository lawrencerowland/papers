import Detours.DipFootpath

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Waves.Route

def curvature (t : ℝ) := turnAt (backbone t)
def spent (t : ℝ) := curvature (max t 0) - curvature (min t 0)
def referenceCost (t : ℝ) := 2*(Last.quiet t + t) + 8*spent t + swingCost t

variable {s t : ℝ}

theorem quiet_order : Monotone Last.quiet := by
  intro s t h
  exact add_le_add (neg_le_neg (smoothTransition.monotone (by linarith : -2*t ≤ -2*s)))
    (smoothTransition.monotone (by linarith : 2*s-1 ≤ 2*t-1))

theorem at_zero : Last.quiet 0 = 0 := by norm_num [Last.quiet,west]

theorem spent_cont : Continuous spent := by
  have hc : Continuous curvature := turn_cont.comp (by unfold backbone Last.quiet west;fun_prop)
  unfold spent
  fun_prop

theorem positive_part (hs : 0 ≤ s) (h : s ≤ t) : curvature s ≤ curvature t := by
  apply turn_le
  simp only [backbone]
  have hx := quiet_order hs
  rw [at_zero] at hx
  nlinarith [quiet_order h]

theorem negative_part (ht : t ≤ 0) (h : s ≤ t) : curvature t ≤ curvature s := by
  apply turn_le
  simp only [backbone]
  have hx := quiet_order ht
  rw [at_zero] at hx
  nlinarith [quiet_order h]

theorem spent_covers (h : s ≤ t) : |curvature s-curvature t| ≤ spent t - spent s := by
  unfold spent
  rcases le_total t 0 with ht|ht
  · rw [min_eq_left ht,min_eq_left (h.trans ht),max_eq_right ht,max_eq_right (h.trans ht),
      abs_of_nonneg (sub_nonneg.mpr (negative_part ht h))]
    linarith
  rcases le_total s 0 with hs|hs
  · rw [min_eq_right ht,min_eq_left hs,max_eq_left ht,max_eq_right hs,abs_le]
    constructor <;> linarith [negative_part le_rfl hs,positive_part le_rfl ht]
  rw [min_eq_right ht,min_eq_right hs,max_eq_left ht,max_eq_left hs,
    abs_of_nonpos (sub_nonpos.mpr (positive_part hs h))]
  linarith

theorem reference_cost_cont : Continuous referenceCost := by
  have hs := spent_cont
  have ht := swing_cost_cont
  unfold referenceCost Last.quiet west
  fun_prop

theorem reference_speed (ht : t ∈ times) (h : s ≤ t) :
    span (routeMap s) (routeMap t) ≤ referenceCost t - referenceCost s := by
  have hq : |Last.quiet t| ≤ 1 := by
    rcases le_total t 0 with ha|ha
    · rw [quiet_left ha];exact west_bdd _
    rw [quiet_right ha];exact east_bdd _ _
  have hm := place_span (backbone s) (backbone t)
    (show |Last.quiet t|+|t| ≤ 2 by linarith [abs_le.mpr ht])
  have he : span (backbone s) (backbone t) = -(Last.quiet s-Last.quiet t) - (s-t) := by
    simp only [span,backbone,abs_of_nonpos (sub_nonpos.mpr (quiet_order h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [he] at hm
  have hh : span (routeMap s) (routeMap t) ≤
      span (place (backbone s)) (place (backbone t)) + |swing s-swing t| := by
    rw [shift s,shift t]
    simp only [span]
    rw [add_sub_add_comm,add_assoc]
    exact add_le_add le_rfl (abs_add_le _ _)
  have hg := spent_covers h
  unfold curvature at hg
  unfold referenceCost
  linarith [swing_range h]

theorem reference_total : referenceCost 1-referenceCost (-1) ≤ 267 := by
  have h1 : Last.quiet 1 = 1 := congrArg Prod.fst backbone_stop
  have h2 : Last.quiet (-1) = -1 := congrArg Prod.fst backbone_start
  have hx : spent 1-spent (-1) ≤ 8*π := by
    norm_num [spent,curvature]
    linarith [(turn_bounds (backbone 1)).2,(turn_bounds (backbone (-1))).2,
      (turn_bounds (backbone 0)).1]
  unfold referenceCost
  rw [h1,h2]
  linarith [Real.pi_le_four,swing_total]

end Descent
end Detours
