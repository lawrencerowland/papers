import Grooves.Rise
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- Smooth tent with unit maximum, vanishing near both endpoints.
    Its slope bound tends to 2 as e decreases. -/
def bump (e t : ℝ) :=
  rise e (2*(1+e)*t-e) - rise e (2*(1+e)*t-(1+e))

variable {e t s x y : ℝ}

@[fun_prop] theorem bump_smooth (e : ℝ) : ContDiff ℝ ∞ (bump e) := by
  unfold bump
  fun_prop

theorem bump_bounds (he : 0 < e) (t : ℝ) : bump e t ∈ Icc (0:ℝ) 1 := by
  unfold bump
  refine ⟨sub_nonneg.mpr (rise_mono he (by linarith)),?_⟩
  exact (sub_le_self _ (rise_bounds he _).1).trans (rise_bounds he _).2

theorem bump_left (he : 0 < e) (h : 2*(1+e)*t ≤ e) : bump e t = 0 := by
  rw [bump,rise_lo he (show 2*(1+e)*t-e ≤ 0 by linarith),
    rise_lo he (by linarith),sub_self]

theorem bump_right (he : 0 < e) (h : 2+e ≤ 2*(1+e)*t) : bump e t = 0 := by
  rw [bump,rise_hi he (show 1 ≤ 2*(1+e)*t-e by linarith),
    rise_hi he (by linarith),sub_self]

theorem bump_zero (he : 0 < e) (h : t ≤ 0 ∨ 1 ≤ t) : bump e t = 0 := by
  rcases h with h|h
  · exact bump_left he (by nlinarith)
  exact bump_right he (by nlinarith)

theorem bump_mid (he : 0 < e) : bump e (1/2) = 1 := by
  rw [bump,rise_hi he (show 1 ≤ 2*(1+e)*(1/2)-e by linarith),
    rise_lo he (by linarith),sub_zero]

theorem bump_near (he : 0 < e) (h : t ≤ 0 ∨ 1 ≤ t) :
    ∀ᶠ u in 𝓝 t, bump e u = 0 := by
  have hc : Continuous fun v : ℝ => 2*(1+e)*v := by fun_prop
  rcases h with h|h
  · filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (show 2*(1+e)*t < e by nlinarith))] with u hu
    exact bump_left he hu.le
  filter_upwards [hc.continuousAt.eventually
    (lt_mem_nhds (show 2+e < 2*(1+e)*t by nlinarith))] with u hu
  exact bump_right he hu.le

theorem bump_lip_order (he : 0 < e) (h : s ≤ t) :
    |bump e t-bump e s| ≤ 2*(1+e)^2*|t-s| := by
  have hm (a : ℝ) :
      rise e (2*(1+e)*t-a)-rise e (2*(1+e)*s-a) ∈ Icc 0 (2*(1+e)^2*|t-s|) := by
    refine ⟨sub_nonneg.mpr (rise_mono he (sub_le_sub (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl)),?_⟩
    apply (le_abs_self _).trans
    apply (rise_lip he _ _).trans
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (show 0 < 2*(1+e) by positivity)]
    exact le_of_eq (by ring)
  have ha := hm e
  have hb := hm (1+e)
  rw [bump,bump,abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem bump_lip (he : 0 < e) (t s : ℝ) :
    |bump e t-bump e s| ≤ 2*(1+e)^2*|t-s| := by
  rcases le_total s t with h|h
  · exact bump_lip_order he h
  rw [abs_sub_comm,abs_sub_comm t]
  exact bump_lip_order he h

theorem choose_small {a b : ℝ} (h : a < b) :
    ∃ e ∈ Ioc (0:ℝ) 1, a*(1+e)^2 < b := by
  have hc : Continuous fun v : ℝ => a*(1+v)^2 := by fun_prop
  have he : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), a*(1+v)^2 < b :=
    (hc.continuousAt.eventually (gt_mem_nhds (show a*(1+(0:ℝ))^2 < b by simpa using h))).filter_mono
      nhdsWithin_le_nhds
  have hl : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
  have hu : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), v < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))
  obtain ⟨e,h₁,h₂,h₃⟩ := (he.and (hl.and hu)).exists
  exact ⟨e,⟨h₂,(show e < 1 from h₃).le⟩,h₁⟩

end Sharp
end Grooves
