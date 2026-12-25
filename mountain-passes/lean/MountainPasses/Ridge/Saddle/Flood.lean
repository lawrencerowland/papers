import MountainPasses.Ridge.Saddle.Fold

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable (g : FiniteScale f) {R s : ℝ}
include g

theorem wave_cont (v : ℝ) (hs : 0 < s) :
    ContinuousAt (Function.uncurry (wave f)) (v,s) := by
  rcases lt_trichotomy v 9 with hv|hv|hv
  · apply (Y_smooth g hv hs).continuousAt.congr
    filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds hv)] with z hz
    exact (if_pos (show z.1 < 9 from hz)).symm
  · subst v
    have hc : ContinuousAt (fun z : XY => f (√z.2)*((9-z.1)/8)) (9,s) :=
      ((g.smooth (sqrt_pos.mpr hs)).continuousAt.comp
        (f := fun z : XY => √z.2) continuousAt_snd.sqrt).mul
          ((continuousAt_const.sub continuousAt_fst).div_const _)
    apply hc.congr
    filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds
      (show (31/32:ℝ) < 9 by norm_num)),continuousAt_fst.preimage_mem_nhds
      (gt_mem_nhds (show (9:ℝ) < 18-31/32 by norm_num)),
      continuousAt_snd.preimage_mem_nhds (lt_mem_nhds hs)] with z ha hb hc
    exact (wave_flank g hc (le_of_lt ha) (le_of_lt hb)).symm
  · have hc := (Y_smooth g (show 18-v < 9 by linarith) hs).continuousAt.comp
      (f := fun z : XY => (18-z.1,z.2)) (x := (v,s))
      ((continuousAt_const.sub continuousAt_fst).prodMk_nhds continuousAt_snd)
    apply hc.neg.congr
    filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds hv)] with z hz
    have ht : 9 < z.1 := hz
    simp only [Function.uncurry,wave,if_neg ht.not_gt,if_pos ht,Function.comp_apply]

theorem measurable_rays (G : ℝ → ℝ → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun v => ∫⁻ s in Ioi (0:ℝ), G s (wave f v s)) := by
  let D := {z : XY | 0 < z.2}
  have hD : MeasurableSet D := measurableSet_lt measurable_const measurable_snd
  have hc : ContinuousOn (Function.uncurry (wave f)) D :=
    fun z hz => (wave_cont g z.1 hz).continuousWithinAt
  have hm := hc.measurable_piecewise (continuous_const (y := (0:ℝ))).continuousOn hD
  have he := (hG.comp (measurable_snd.prodMk hm)).lintegral_prod_right'
    (ν := volume.restrict (Ioi (0:ℝ)))
  convert he using 1
  funext v
  symm
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [Function.comp_apply,Function.uncurry]
  simp only [Set.piecewise,if_pos (show (v,s) ∈ D from hs),Function.uncurry]

theorem filled_eq (hh : 0 < h) (hR : 0 < R) (he : h ≤ f R)
    (hb : 5/4*B f h ≤ R^2) (hv : v < 9) :
    filled f h R v = min (R^2) (Q f h v) := by
  have h1 := reach_ge g hR he
  have h9 := reach_lt g hh hR
  have cmp {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (ht : b < 9) :
      Q f h a ≤ Q f h b := by
    rw [at_seam (by linarith : 31/32 ≤ a),at_seam (by linarith : 31/32 ≤ b)]
    have hb' := tau_pos (by linarith : -8 < 1-b)
    have ha' := tau_pos (by linarith : -8 < 1-a)
    exact g.A_gauge.strict.monotoneOn (div_pos hh ha') (div_pos hh hb')
      (div_le_div_of_nonneg_left hh.le hb' (by unfold tau;linarith))
  unfold filled
  rcases le_total v (reach f h R) with hl|hl
  · rw [min_eq_left hl]
    symm
    apply min_eq_right
    rcases le_total v 1 with hu|hu
    · exact (Q_bounds g hh hu).2.trans hb
    exact (cmp hu hl h9).trans_eq (reach_Q g hh hR he)
  rw [min_eq_right hl,reach_Q g hh hR he]
  exact (min_eq_left ((reach_Q g hh hR he).symm.trans_le (cmp h1 hl hv))).symm

def slab (R h : ℝ) (s y : ℝ) : ℝ≥0∞ :=
  (Iic (R^2)).indicator (fun _ => (Ioc 0 h).indicator (1 : ℝ → ℝ≥0∞) y) s

theorem ray_mass (hh : 0 < h) (hR : 0 < R) (he : h ≤ f R)
    (hb : 5/4*B f h ≤ R^2) (hv : v < 9) :
    (∫⁻ s in Ioi (0:ℝ), slab R h s (Y f v s)) =
      ENNReal.ofReal (filled f h R v) := by
  have eq : (∫⁻ s in Ioi (0:ℝ), slab R h s (Y f v s)) =
      ∫⁻ s, (Ioc 0 (filled f h R v)).indicator (1 : ℝ → ℝ≥0∞) s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : 0 < s
    · have hp := Y_pos g hv hs
      simp only [slab,indicator,mem_Ioi,hs,mem_Ioc,mem_Iic,if_true,hp,true_and,
        filled_eq g hh hR he hb hv,le_min_iff,Y_le g hv hs hh,Pi.one_apply]
      split_ifs <;> first | rfl | tauto
    rw [indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs),indicator_of_notMem
      (show s ∉ Ioc 0 (filled f h R v) from fun hz => hs hz.1)]
  rw [eq,lintegral_indicator_one measurableSet_Ioc,Real.volume_Ioc,sub_zero]

theorem ray_empty (R h : ℝ) (hv : v < 9) :
    (∫⁻ s in Ioi (0:ℝ), slab R h s (-Y f v s)) = 0 := by
  have he : EqOn (fun s => slab R h s (-Y f v s)) (fun _ => 0) (Ioi (0:ℝ)) := by
    intro s hs
    have hn : -Y f v s ∉ Ioc 0 h := fun ha => (neg_nonpos.mpr (Y_pos g hv hs).le).not_gt ha.1
    simp only [slab,indicator_of_notMem hn]
    simp
  rw [setLIntegral_congr_fun measurableSet_Ioi he]
  simp

end MountainPasses.Ridge.Sector
