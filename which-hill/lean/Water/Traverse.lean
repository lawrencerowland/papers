import Water.ZeroLine

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open SixCases
variable {H N V : ℝ}

theorem assemble (h : ready H) (L : ℝ) :
    ∃ C > (0:ℝ), ∀ N ≥ H, ∀ u ∈ Icc (98:ℝ) 99, ∀ V ∈ Icc N (2*N), sin (V^3) = 0 →
      ∀ d, Road (bank u) (0,0) (straightPoint (rowV V)) d L →
        limited (landscape u) 400 (400+d) (C*N) := by
  obtain ⟨A,_,ha⟩ := descent
  obtain ⟨B,_,hb⟩ := final_leg h
  obtain ⟨K,hk,hh⟩ := up_map
  let M := max (max A L) (max (2*H^2) B)
  have h₀ : 0 < H := by linarith [h.1]
  have hm : 2*H^2 ≤ M := le_trans (le_max_left ..) (le_max_right ..)
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hk' : 0 < K := by linarith
  have hback := back_pos
  refine ⟨K*(back*(4*M)),by positivity,fun N hn u hu V hv hz d hd => ?_⟩
  have hN := h₀.trans_le hn
  have hM : M ≤ M*N := le_mul_of_one_le_right hp.le (by linarith [h.1])
  have hl : max A L ≤ M*N := (le_max_left _ _).trans hM
  have ht : max (H^2*(V-H)) B ≤ M*N := by
    refine max_le ?_ ((le_max_right ..).trans ((le_max_right ..).trans hM))
    linarith only [mul_le_mul_of_nonneg_right hm hN.le,
      mul_le_mul_of_nonneg_left (show V-H ≤ 2*N by linarith [hv.2]) (sq_nonneg H)]
  have ha' := ((ha u).chain hd).larger (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 2))
  have hb' := ((bent_leg hu.1 h (hn.trans hv.1) hz).chain (hb u hu)).larger
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  have hf := (ha'.chain hb').full
  rw [zero_add,add_zero,max_self] at hf
  convert hh u hu d _ hf using 1
  ring

/-- On any sufficiently small positive reduction of the swing there
is an exact dry walk of length O(1 / √(reduction)). -/
theorem exact_leg (h : ready H) :
    ∃ C > (0:ℝ), ∀ N ≥ H, ∀ u ∈ Icc (98:ℝ) 99,
      (H/N)^2 ≤ 1-gain u → limited (landscape u) 400 400 (C*N) := by
  obtain ⟨C,hC,hc⟩ := assemble h 1
  refine ⟨C,hC,fun N hn u hu hm => ?_⟩
  obtain ⟨V,hv,hz⟩ := meet_zero (h.1.trans hn)
  simpa only [add_zero] using hc N hn u hu V hv hz _ (centre_ride hu.1 h hn hv.1 hm)

end Water.Fare
