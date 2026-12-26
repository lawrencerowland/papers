import Detours.DipPair
import Detours.Tick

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

def clampTime (t : ℝ) := max (1/132) (min t (1/128))
def offsetTime (t : ℝ) := (4*clampTime t)⁻¹-32
def swing (t : ℝ) := amplitude * sin (4*π * curve (offsetTime t))
def swingCost (t : ℝ) := -(amplitude * (4*π)) * tick (offsetTime t)

variable {s t : ℝ}

theorem clock_limits (t : ℝ) : clampTime t ∈ Icc (1/132:ℝ) (1/128) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem inverse_slot {v : ℝ} (hv : v ∈ Icc (1/132:ℝ) (1/128)) :
    (4*v)⁻¹ ∈ Icc (32:ℝ) 33 := by
  have h : 0 < 4*v := by linarith [hv.1]
  rw [mem_Icc,le_inv_comm₀ (by norm_num) h,inv_le_comm₀ h (by norm_num)]
  constructor <;> linarith [hv.1,hv.2]

theorem offset_ok (t : ℝ) : offsetTime t ∈ Icc (0:ℝ) 1 := by
  have h := inverse_slot (clock_limits t)
  unfold offsetTime
  constructor <;> linarith [h.1,h.2]

theorem offset_order (h : s ≤ t) : offsetTime t ≤ offsetTime s := by
  have he : clampTime s ≤ clampTime t := max_le_max le_rfl (min_le_min h le_rfl)
  have hs : 0 < 4*clampTime s := by linarith [(clock_limits s).1]
  apply sub_le_sub _ le_rfl
  exact (inv_le_inv₀ (by linarith : 0 < 4*clampTime t) hs).mpr (by linarith)

theorem swing_cost_cont : Continuous swingCost := by
  have h (t : ℝ) : 4*clampTime t ≠ 0 := ne_of_gt (by linarith [(clock_limits t).1])
  have hc : Continuous clampTime := by unfold clampTime;fun_prop
  unfold swingCost tick offsetTime
  fun_prop (disch := assumption)

theorem swing_range (h : s ≤ t) : |swing s-swing t| ≤ swingCost t-swingCost s := by
  unfold swing
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ amplitude by norm_num [amplitude])]
  apply (mul_le_mul_of_nonneg_left (sine _ _) (by norm_num [amplitude] : 0 ≤ amplitude)).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4*π),abs_sub_comm]
  have h' := curve_range (offset_ok s) (offset_order h)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 4*π))
    (by norm_num [amplitude] : 0 ≤ amplitude)).trans
  exact le_of_eq (by unfold swingCost;ring)

theorem swing_total : swingCost 1-swingCost (-1) ≤ 3 := by
  have he : offsetTime 1 = 0 := by norm_num [offsetTime,clampTime]
  have he' : offsetTime (-1) = 1 := by norm_num [offsetTime,clampTime]
  rw [swingCost,swingCost,he,he']
  have h : tick 1 - tick 0 ≤ 3 := by
    unfold tick
    linarith [smoothTransition.nonneg (16*0-3),smoothTransition.le_one (13-16*0),
      smoothTransition.le_one (16*1-3),smoothTransition.nonneg (13-16*1)]
  rw [show -(amplitude * (4*π))*tick 0 - -(amplitude * (4*π))*tick 1 =
    amplitude * (4*π)*(tick 1-tick 0) by ring]
  apply (mul_le_mul_of_nonneg_left h (by unfold amplitude;positivity)).trans
  unfold amplitude
  linarith [Real.pi_le_four]

theorem clock_off (h : t ∉ Icc (1/132:ℝ) (1/128)) : offsetTime t ∉ Waves.active := by
  rcases not_and_or.mp h with ht|ht
  · have he : clampTime t = 1/132 := max_eq_left ((min_le_left _ _).trans (lt_of_not_ge ht).le)
    norm_num [offsetTime,he,Waves.active]
  have he : clampTime t = 1/128 := by rw [clampTime,min_eq_right (lt_of_not_ge ht).le,max_eq_right (by norm_num)]
  norm_num [offsetTime,he,Waves.active]

theorem swing_zero (h : t ∉ Icc (1/132:ℝ) (1/128)) : swing t = 0 := by
  simp [swing,curve_off (clock_off h)]

theorem angle_ref (t : ℝ) :
    angle (frequency one) (4*t) = 4*π * curve (offsetTime t) := by
  by_cases ht : t ∈ Icc (1/132:ℝ) (1/128)
  · have hv : within 32 (offsetTime t) = t := by
      have hh : clampTime t = t := by
        rw [clampTime,min_eq_left ht.2,max_eq_right ht.1]
      unfold within offsetTime
      rw [hh];push_cast
      have hp : 0 < t := by linarith [ht.1]
      field_simp
      ring
    have h := phase_at (frequency one) (by norm_num : 0 < (32:ℕ)) (offset_ok t)
    rw [hv,frequency,one_turn,Nat.cast_one,mul_one] at h
    exact h
  have hz : cell (4*t) ≠ 32 := by
    intro he
    have h1 : (32:ℝ) ≤ (4*t)⁻¹ := by
      have h := Nat.le_floor_iff' (show (32:ℕ) ≠ 0 by norm_num) |>.mp (show 32 ≤ ⌊(4*t)⁻¹⌋₊ from he.ge)
      simpa using h
    have h2 : (4*t)⁻¹ < 33 := by
      have hh := Nat.lt_floor_add_one ((4*t)⁻¹)
      change (4*t)⁻¹ < cell (4*t)+1 at hh
      rw [he] at hh;push_cast at hh;linarith
    have hp : 0 < 4*t := inv_pos.mp (by linarith)
    rw [le_inv_comm₀ (by norm_num) hp] at h1
    rw [inv_lt_comm₀ hp (by norm_num)] at h2
    exact ht ⟨by linarith,by linarith⟩
  simp [angle,frequency,one,hz,curve_off (clock_off ht)]

end Descent
end Detours
