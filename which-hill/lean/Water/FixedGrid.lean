import Mathlib.Analysis.Real.Pi.Irrational
import Water.StepGain

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! The next readings can be laid out before any reply. A quarter
of a turn at the critical setting separates the two sides. -/

def spacing := π/199

theorem spacing_ok : 0 < spacing ∧ spacing < 1/40 :=
  ⟨by unfold spacing;positivity,by unfold spacing;linarith [pi_le_four]⟩

structure Grid (k : ℝ) : Prop where
  big : 129 < k
  still : sin (√k) = 0
  edge : sin (k*199) ≠ 0

theorem mark_grid (M : ℝ) : ∃ k > M, Grid k := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 129 M)
  obtain ⟨hh,hj⟩ := max_lt_iff.mp hn
  have hp : (0:ℝ) < n := by linarith
  have hm : (n:ℝ) < (n*π)^2 := by
    have h : (n:ℝ) < n*π := by nlinarith [half_turn]
    nlinarith
  refine ⟨_,hj.trans hm,hh.trans hm,?_,?_⟩
  · rw [sqrt_sq (by positivity : (0:ℝ) ≤ n*π),sin_nat_mul_pi]
  rw [sin_ne_zero_iff]
  intro b hb
  have h₁ : n ≠ 0 := by exact_mod_cast hp.ne'
  have h₂ : (199*n^2 : ℕ) ≠ 0 := by positivity
  apply (irrational_pi.natCast_mul h₂).ne_int b
  apply mul_right_cancel₀ (Real.pi_pos.ne')
  rw [hb]
  push_cast
  ring

def unitShift (k u : ℝ) := 16 * location u k⁻¹

def readSum (k u : ℝ) := (unitShift k u)^2 + (unitShift (k+spacing) u)^2

theorem fast_site (hk : 128 ≤ k) (hu : 99 ≤ u) :
    unitShift k u = 2*Thread.gain u*sin (k*u) := by
  rw [unitShift,high_wave hu hk,waveAt];ring

theorem slow_zero (hk : Grid k) (hu : u ≤ 99) : unitShift k u = 0 := by
  rw [unitShift,slow_at hu (by linarith [hk.big]),hk.still];ring

theorem slow_small (hk : Grid k) (hu : u ≤ 99) {j : ℝ} (hj : |j-k| ≤ spacing) :
    |unitShift j u| < 1 := by
  have hs := spacing_ok
  have ha := abs_le.mp hj
  have hb : 128 ≤ j := by linarith [ha.1,hk.big,hs.2]
  have hp : 0 < j := by linarith
  have hq : 0 < k := by linarith [hk.big]
  have hi : 4 ≤ √j := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hw : |√j-√k| < 1/4 := by
    have h : |√j-√k| * (√j+√k) ≤ spacing := by
      rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg j) (sqrt_nonneg k)),← abs_mul,
        mul_comm (√j-√k),← sq_sub_sq,sq_sqrt hp.le,sq_sqrt hq.le]
      exact hj
    by_contra! hn
    nlinarith [sqrt_nonneg k,hs.2]
  have hc := slope_sin (√j) (√k)
  rw [hk.still,sub_zero] at hc
  obtain ⟨hl,hr⟩ := range_amp u hi
  have h₀ := (RootRidge.gain_bound u).1
  rw [unitShift,slow_at hu hb,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16),
    abs_of_nonneg (show 0 ≤ amplitude u (√j) by linarith)]
  have hg := mul_le_mul hr (hc.trans hw.le) (abs_nonneg _) (by norm_num)
  linarith

theorem slow_low (hk : Grid k) (hu : u ≤ 99) : readSum k u < 1 := by
  have hh := slow_small hk hu (show |k+spacing-k| ≤ spacing by
    rw [add_sub_cancel_left,abs_of_pos spacing_ok.1])
  rw [readSum,slow_zero hk hu];nlinarith [sq_abs (unitShift (k+spacing) u),
    abs_nonneg (unitShift (k+spacing) u)]

end Water.Track
