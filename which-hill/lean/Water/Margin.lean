import Water.Boardwalk

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open LogRidge (swing invSq slow runs width_limit swing_bound)

def margin (t : ℝ) := 4*swing t
def drift (u y : ℝ) :=
  if u ≤ 98 then (bonus u * min (√y) 1 + margin (slow y))*sin (phase y)/16 else 0

def offset (u j : ℝ) := if u ≤ 98 then j-1 else -gain u
def readOff (u : ℝ) (w : Plane) := bump (offset u (4*w.1)*w.2/16)
def pick (y : ℝ) := (swing (slow y),sin (phase y))
def sample (u y : ℝ) := readOff u (pick y)

theorem margin_pos (ht : 0 < t) : 0 < margin t := by
  unfold margin swing invSq
  positivity

theorem margin_limit : Tendsto margin atTop (𝓝 0) := by
  convert (width_limit.const_mul (2:ℝ)) using 1
  · ext t;unfold margin LogRidge.extraWidth;ring
  · simp

theorem drift_zero (u : ℝ) : drift u 0 = 0 := by simp [drift,phase]

theorem drift_bdd (u y : ℝ) :
    |drift u y| ≤ (min (√y) 1+|margin (slow y)|)/16 := by
  have hp : 0 ≤ min (√y) 1 := le_min (sqrt_nonneg _) zero_le_one
  unfold drift
  split_ifs
  · rw [abs_div,abs_of_pos (show (0:ℝ)<16 by norm_num),abs_mul]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    apply le_trans (abs_add_le _ _)
    rw [abs_of_nonneg (mul_nonneg (bonus_bound u).1 hp)]
    exact add_le_add (mul_le_of_le_one_left hp (bonus_bound u).2) le_rfl
  rw [abs_zero]
  positivity

theorem drift_in (u y : ℝ) : |drift u y| ≤ 3/16 := by
  refine (drift_bdd u y).trans ?_
  rw [margin,abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num)]
  linarith [min_le_right (√y) 1,swing_bound (slow y)]

theorem drift_cont (u : ℝ) : Continuous (drift u) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases h : y = 0
  · subst y
    rw [continuousAt_iff_punctured_nhds,drift_zero,tendsto_zero_iff_abs_tendsto_zero]
    have hr : Tendsto slow (𝓝[≠] 0) atTop :=
      tendsto_neg_atBot_atTop.comp tendsto_log_nhdsNE_zero
    have ht : Tendsto (fun y => min (√y) 1) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa using ((continuous_sqrt.min (continuous_const (y := (1:ℝ)))).continuousWithinAt
        (x := (0:ℝ)) (s:={(0:ℝ)}ᶜ)).tendsto
    have hh := (ht.add (margin_limit.comp hr).abs).div_const 16
    rw [abs_zero,zero_add,zero_div] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall (drift_bdd u))
  unfold drift margin swing invSq slow phase
  split_ifs <;> fun_prop (disch := first | exact h | positivity)

theorem readOff_smooth (u : ℝ) : ContDiff ℝ ∞ (readOff u) := by
  unfold readOff offset bump
  split_ifs <;> fun_prop

theorem sample_eq (u : ℝ) (hy : y ≤ 1/128) :
    sample u y = bump (drift u y-centre u y) := by
  rw [swing_near _ hy,drift,sample,readOff,offset,pick,margin]
  split_ifs with hu
  · rw [gain_one hu,min_eq_left (sqrt_le_one.mpr (by linarith : y ≤ 1))]
    congr 1;ring
  rw [bonus_off (le_of_not_ge hu)]
  congr 1;ring

end Water.RootRidge
