import Detours.BankViews

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Descent Waves.Route
variable {N : Plan} {L : ℝ → ℝ} {t s : ℝ}

theorem ridge_exact (N : Plan) (t : ℝ) :
    plain N still (Last.quiet t,t) = level t := by
  rcases le_total t 0 with h|h
  · rw [plain_left _ _ _ h];exact quiet_level t
  have ht : Last.quiet t = high N still t := by
    simp [forward h,high,top,still]
  rw [ht]
  exact high_value fixed_slider N h

theorem route_dry (N : Plan) (hL : Slider L) (ht : t ∈ times) :
    400 ≤ plain N L (Last.quiet t,t) :=
  (same_below N fixed_slider hL le_rfl _).mp ((bridge ht).trans_eq (ridge_exact N t).symm)

theorem on_pass (N : Plan) (hL : Slider L) : (400:ℝ) ∈ floors (plain N L) :=
  ⟨Last.quiet,id,footpath,fun _ ht => route_dry N hL ht⟩

theorem level_cap (N : Plan) (L : ℝ → ℝ) {r : ℝ} (hr : r ∈ floors (plain N L)) :
    r ≤ 400 := by
  obtain ⟨X,Y,hw,hg⟩ := hr
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  exact ((hg t ht).trans (plain_max N L _ (hw.2.2.2.2.2.2 _ ht).2)).trans_eq (by rw [he,pass_row])

theorem pass_at (N : Plan) (hL : Slider L) : bestPass (mapHill N L) = 400 := by
  rw [bestPass,mapHill,move_floors,move_floors]
  have hr := on_pass N hL
  exact le_antisymm (csSup_le ⟨400,hr⟩ fun _ h => level_cap _ _ h)
    (le_csSup (floors_bdd _) hr)

theorem exact_ref (N : Plan) : Last.feasible (mapHill N still) 400 := by
  rw [mapHill,move_bills,move_bills]
  refine ⟨Last.quiet,id,footpath,?_⟩
  have h := account_iff.mp list_drops
  simpa only [Function.comp_def,ref_height,id_eq,ridge_exact] using h

def runnerLine (t : ℝ) := place (backbone t)
def seconds (t : ℝ) := 2*(Last.quiet t + t) + 8*spent t

theorem starts : runnerLine (-1) = P := by
  rw [runnerLine,backbone_start,place]
  have hh : across.map.symm P = P := across.flip.left
  rw [hh];exact wrap.flip.left

theorem ends : runnerLine 1 = Q := by
  rw [runnerLine,backbone_stop,place]
  have hh : across.map.symm Q = Q := across.flip.right
  rw [hh];exact wrap.flip.right

theorem in_yard (ht : t ∈ times) : runnerLine t ∈ yard :=
  ⟨wrap.flip.into (across.flip.into (in_square (footpath.2.2.2.2.2.2 _ ht).1
    (footpath.2.2.2.2.2.2 _ ht).2)),le_rfl⟩

theorem see (N : Plan) (L : ℝ → ℝ) (t : ℝ) :
    mapHill N L (runnerLine t) = plain N L (Last.quiet t,t) := by
  change plain N L (across.map (wrap.map (place (backbone t)))) = _
  rw [place_ok];rfl

theorem time_change (ht : t ∈ times) (h : s ≤ t) :
    span (runnerLine s) (runnerLine t) ≤ seconds t - seconds s := by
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
  have hg := spent_covers h
  unfold curvature at hg
  unfold runnerLine seconds
  linarith

theorem time_cap : seconds 1 - seconds (-1) ≤ 264 := by
  have h1 : Last.quiet 1 = 1 := congrArg Prod.fst backbone_stop
  have h2 : Last.quiet (-1) = -1 := congrArg Prod.fst backbone_start
  have hx : spent 1-spent (-1) ≤ 8*π := by
    norm_num [spent,curvature]
    linarith [(turn_bounds (backbone 1)).2,(turn_bounds (backbone (-1))).2,
      (turn_bounds (backbone 0)).1]
  unfold seconds
  rw [h1,h2]
  linarith [Real.pi_le_four]

end Bank
end Detours
