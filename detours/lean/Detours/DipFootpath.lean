import Detours.DipReference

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

def backbone (t : ℝ) : Plane := (Last.quiet t,t)
def routePoint (t : ℝ) : Plane := (Last.quiet t + swing t,t)
def routeMap (t : ℝ) := place (routePoint t)

variable {t : ℝ} {N : Plan}

theorem backbone_start : backbone (-1) = P := by simp [backbone,P,quiet_left,west]
theorem backbone_stop : backbone 1 = Q := by norm_num [backbone,Q,Last.quiet,west]

theorem forward (h : 0 ≤ t) : Last.quiet t = S (2*t-1) := by
  rw [quiet_right h]
  simp [east]

theorem right_turn (h : 0 ≤ t) :
    routePoint t = (centre (sway (frequency one)) t,t) := by
  rw [routePoint,forward h,sway_read,angle_ref]
  by_cases ht : t ∈ Icc (1/132:ℝ) (1/128)
  · rw [smoothTransition.zero_of_nonpos (by linarith [ht.2] : 128*t-1 ≤ 0),sub_zero,one_mul]
    rfl
  rw [swing_zero ht,curve_off (clock_off ht)]
  simp

theorem left_turn (h : t ≤ 0) : routePoint t = (west t,t) := by
  rw [routePoint,quiet_left h,swing_zero (fun ht => by linarith [ht.1]),add_zero]

theorem route_start : routeMap (-1) = P := by
  have h : routePoint (-1) = P := by rw [left_turn (by norm_num),west_mark]
  rw [routeMap,h,place]
  have hh : across.map.symm P = P := across.flip.left
  rw [hh];exact wrap.flip.left

theorem route_end : routeMap 1 = Q := by
  have h : routePoint 1 = Q := by rw [right_turn (by norm_num),centre,east_mark]
  rw [routeMap,h,place]
  have hh : across.map.symm Q = Q := across.flip.right
  rw [hh];exact wrap.flip.right

theorem inside_route (ht : t ∈ times) : routeMap t ∈ yard := by
  have hy : t ∈ strip := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨wrap.flip.into (across.flip.into ?_),le_rfl⟩
  change routePoint t ∈ frame
  rcases le_total t 0 with h|h
  · rw [left_turn h];exact in_square (west_in _) hy
  rw [right_turn h];exact in_square (east_in _ _) hy

theorem route_read (N : Plan) (t : ℝ) :
    hills N (routeMap t) = base (sway (frequency N)) (routePoint t) := by
  change base (sway (frequency N)) (across.map (wrap.map (place (routePoint t)))) = _
  rw [place_ok]

theorem ref_height (t : ℝ) : hills one (routeMap t) = level t := by
  rw [route_read]
  rcases le_total t 0 with h|h
  · rw [left_turn h];exact west_top _ h
  rw [right_turn h];exact east_top _ h

theorem shared_route (he : Agree 2049 one N) (ht : t ∈ times) :
    400 ≤ hills N (routeMap t) := by
  by_cases hh : hills one (routeMap t) = hills N (routeMap t)
  · rw [← hh,ref_height];exact bridge ht
  obtain ⟨hb,hy,hz⟩ := differs he hh
  have ht' : Y (routeMap t) = t := congrArg Prod.snd (place_ok (routePoint t))
  have hs : t ∈ Icc (0:ℝ) edgeY := (ht'.symm.trans hz).symm ▸ hb.1
  have hq : routePoint t = (0,t) := by
    have hh : t < 1/132 := hs.2.trans_lt (by norm_num [edgeY])
    rw [routePoint,forward hs.1,swing_zero (fun h => hh.not_ge h.1),
      smoothTransition.zero_of_nonpos (by linarith : 2*t-1 ≤ 0),zero_add]
  rw [routeMap,hq,core (by norm_num) ⟨hs.1,hs.2.trans (by norm_num [edgeY])⟩]
  exact spine _ ⟨hs.1,hs.2.trans (by norm_num [edgeY])⟩

theorem shift (t : ℝ) :
    routeMap t = ((place (backbone t)).1,(place (backbone t)).2 + swing t) := by
  by_cases ht : t ∈ Icc (1/132:ℝ) (1/128)
  · have hh : t ∈ Icc (0:ℝ) (1/64) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h : Last.quiet t = 0 := (forward hh.1).trans
      (smoothTransition.zero_of_nonpos (by linarith [ht.2]))
    have ha : |swing t| ≤ 1/8 := by
      unfold swing
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
        (by norm_num [amplitude])
    rw [routeMap,routePoint,backbone,h,zero_add,core ha hh,core (by norm_num) hh]
    simp
  rw [routeMap,routePoint,backbone,swing_zero ht,add_zero,add_zero]

end Descent
end Detours
