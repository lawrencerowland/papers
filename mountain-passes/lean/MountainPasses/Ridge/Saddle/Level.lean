import MountainPasses.Ridge.Saddle.Wave

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable (g : FiniteScale f) {d s : ℝ}
include g

theorem level_deriv (hd : 0 < d) (hs : 0 < s) : 0 < deriv (level f d) s := by
  have he : level f d = Y f (turn d) := funext fun _ => level_pos_side hd
  rw [he]
  exact Y_dpos g (turn_pos.mpr hd) hs

theorem level_pos_sm (hd : 0 < d) (hs : 0 < s) :
    ContDiffAt ℝ ∞ (Function.uncurry (level f)) (d,s) := by
  by_cases he : d = 1
  · subst d
    apply ((g.B_gauge.inv_smooth hs).comp (f := Prod.snd) (1,s)
      contDiffAt_snd).congr_of_eventuallyEq
    have hh : turn 1 < 1/4 := by rw [turn_one]; norm_num
    have hc : ContinuousAt (fun z : XY => turn z.1) (1,s) :=
      turn_cont.continuousAt.comp continuousAt_fst
    filter_upwards [hc.preimage_mem_nhds (gt_mem_nhds hh)] with z hz
    exact level_axis (le_of_lt hz)
  have ht : ContDiffAt ℝ ∞ turn d :=
    ((Real.contDiffAt_arccos (by linarith) he).mul contDiffAt_const).div_const _
  have hg : ContDiffAt ℝ ∞ (fun z : XY => (turn z.1,z.2)) (d,s) :=
    (ht.comp (f := Prod.fst) (d,s) contDiffAt_fst).prodMk contDiffAt_snd
  apply ((Y_smooth g (turn_pos.mpr hd) hs).comp (g := Function.uncurry (Y f)) (d,s) hg).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds hd)] with z hz
  exact level_pos_side hz

theorem level_at_zero (hs : 0 < s) :
    Function.uncurry (level f) =ᶠ[𝓝 (0,s)]
      (fun z : XY => f (√z.2) * (18/π/8 * arcsin z.1)) := by
  have ht : ContinuousAt (fun z : XY => turn z.1) (0,s) :=
    turn_cont.continuousAt.comp continuousAt_fst
  have hl : 31/32 < turn 0 := by rw [turn_zero]; norm_num
  have hu : turn 0 < 18-31/32 := by rw [turn_zero]; norm_num
  filter_upwards [ht.preimage_mem_nhds (lt_mem_nhds hl),ht.preimage_mem_nhds (gt_mem_nhds hu),
    continuousAt_snd.preimage_mem_nhds (lt_mem_nhds hs)] with z hz hq hr
  exact level_flank g hr (le_of_lt hz) (le_of_lt hq)

theorem level_sm (d : ℝ) (hs : 0 < s) :
    ContDiffAt ℝ ∞ (Function.uncurry (level f)) (d,s) := by
  rcases lt_trichotomy d 0 with hl|hl|hl
  · have he := (level_pos_sm g (neg_pos.mpr hl) hs).comp (d,s)
      (show ContDiffAt ℝ ∞ (fun z : XY => (-z.1,z.2)) (d,s) by fun_prop)
    apply he.neg.congr_of_eventuallyEq
    filter_upwards with z
    exact (by change level f z.1 z.2 = - level f (-z.1) z.2; rw [level_neg,neg_neg])
  · subst d
    have hf := (g.smooth (sqrt_pos.mpr hs)).comp (0,s)
      (show ContDiffAt ℝ ∞ (fun z : XY => √z.2) (0,s) from contDiffAt_snd.sqrt hs.ne')
    have ha : ContDiffAt ℝ ∞ (fun z : XY => arcsin z.1) (0,s) :=
      (Real.contDiffAt_arcsin (by norm_num : (0:ℝ) ≠ -1) zero_ne_one).comp
        (f := Prod.fst) (0,s) contDiffAt_fst
    exact (hf.mul (contDiffAt_const.mul ha)).congr_of_eventuallyEq (level_at_zero g hs)
  exact level_pos_sm g hl hs

theorem S_sm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (S f) z := by
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have ha := (level_sm g (direction z) hs).comp z ((direction_sm hz).prodMk
    (contDiffAt_id.norm_sq (𝕜 := ℝ)))
  apply ha.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with y hy
  exact if_neg hy

theorem S_size {z : ℂ} (hz : z ≠ 0) : |S f z| ≤ 2*f ‖z‖ := by
  rw [S,if_neg hz]
  simpa only [Real.sqrt_sq (norm_nonneg z)] using
    level_size g (sq_pos_of_pos (norm_pos_iff.mpr hz)) (direction z)

theorem S_cont : Continuous (S f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt,show S f 0 = 0 by simp [S]]
    have hs : Tendsto (fun z : ℂ => 2*‖z‖*f 1) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℂ => 2*‖z‖*f 1) by fun_prop).continuousAt
        (x := 0) |>.tendsto
    apply squeeze_zero_norm' _ hs
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    by_cases h0 : z = 0
    · simp [h0,S]
    have hl : ‖z‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hz
    rw [Real.norm_eq_abs]
    linarith only [S_size g h0,g.chord (norm_pos_iff.mpr h0) hl.le]
  exact (S_sm g hz).continuousAt

end MountainPasses.Ridge.Sector
