import MountainPasses.Ridge.Saddle.Sector
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

theorem zero_middle (hv : 3/4 ≤ v) :
    Q f h v = edge f h (1-v) := by
  rw [Q,edge_done (travel_done hv),sub_self,mul_zero,add_zero]

theorem at_seam (hv : 31/32 ≤ v) : Q f h v = A f (h/tau (1-v)) := by
  rw [zero_middle (by linarith : 3/4 ≤ v),edge_start (by linarith : 1-v ≤ 1/32)]

theorem at_axis (hv : v ≤ 1/4) : Q f h v = B f h := by
  rw [Q,ramp_zero hv,zero_mul,add_zero,edge_done (by linarith : 1/16 ≤ 1-v)]

theorem central (hv : v ≤ 3/4) :
    Q f h v = B f h + ramp v * (B f h - edge f h (travel v)) := by
  rw [Q,edge_done (by linarith : 1/16 ≤ 1-v)]

variable (g : FiniteScale f)
include g

theorem Q_sm (hh : 0 < h) (hv : v < 9) :
    ContDiffAt ℝ ∞ (Function.uncurry (Q f)) (h,v) := by
  have h1 := (edge_sm g hh (by linarith : -8 < 1-v)).comp (h,v)
    (show ContDiffAt ℝ ∞ (fun z : XY => (z.1,1-z.2)) (h,v) by fun_prop)
  have h2 := (edge_sm g hh (by linarith [travel_nn v] : -8 < travel v)).comp (h,v)
    (contDiffAt_fst.prodMk (travel_sm.contDiffAt.comp (h,v) contDiffAt_snd))
  exact h1.add ((ramp_sm.contDiffAt.comp (h,v) contDiffAt_snd).mul
    (((g.B_gauge.smooth hh).comp (g := B f) (h,v) contDiffAt_fst).sub h2))

theorem Q_simple (hh : 0 < h) (hv : v ≤ 3/4) :
    B f h ≤ Q f h v ∧ Q f h v ≤ 5/4*B f h := by
  rw [central hv]
  have he := (edge_range g hh (travel_nn v)).2
  have hp := edge_pos g hh (show -8 < travel v by linarith [travel_nn v])
  obtain ⟨ha,hb⟩ := ramp_range v
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr he))
  linarith [mul_le_mul hb (sub_le_self (B f h) hp.le) (sub_nonneg.mpr he)
    (by norm_num : (0:ℝ) ≤ 1/4)]

theorem Q_pos (hh : 0 < h) (hv : v < 9) : 0 < Q f h v := by
  rcases le_total v (3/4) with hl|hl
  · exact (g.B_gauge.pos hh).trans_le (Q_simple g hh hl).1
  rw [zero_middle hl]
  exact edge_pos g hh (by linarith)

theorem Q_bounds (hh : 0 < h) (hv : v ≤ 1) :
    A f (h/2) ≤ Q f h v ∧ Q f h v ≤ 5/4*B f h := by
  rcases le_total v (3/4) with hl|hl
  · obtain ⟨ha,hb⟩ := Q_simple g hh hl
    have he := g.A_gauge.strict.monotoneOn (half_pos hh) hh (half_le_self hh.le)
    exact ⟨he.trans (by linarith [g.B_lower hh,g.A_gauge.pos hh]),hb⟩
  rw [zero_middle hl]
  obtain ⟨ha,hb⟩ := edge_range g hh (sub_nonneg.mpr hv)
  have ht := tau_pos (by linarith : -8 < 1-v)
  exact ⟨le_trans (g.A_gauge.strict.monotoneOn (half_pos hh) (div_pos hh ht)
    (div_le_div_of_nonneg_left hh.le ht (by unfold tau;linarith))) ha,
      by linarith [g.B_gauge.pos hh]⟩

theorem edge_cont (hh : 0 < h) : ContinuousOn (edge f h) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  exact ((edge_sm g hh (show -8 < t by linarith)).comp t
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

/-- We return the seam deficit by integrating it in a new coordinate.
The speed vanishes near the axis, and the seam deficit vanishes before
the return reaches the outer strip. -/
theorem equation_four (hh : 0 < h) : (∫ v in (0:ℝ)..1, Q f h v) = B f h := by
  let D := fun t => B f h - edge f h t
  have hc : ContinuousOn D (Ici 0) := continuousOn_const.sub (edge_cont g hh)
  have ht : Continuous (D ∘ travel) := hc.comp_continuous travel_sm.continuous travel_nn
  have hw : IntervalIntegrable (fun v => edge f h (1-v)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact (edge_cont g hh).comp (continuous_const.sub continuous_id).continuousOn
      (fun x hx => sub_nonneg.mpr hx.2)
  have hi := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := travel) (f' := ramp) (g := D) (fun x _ => travel_d x) ramp_sm.continuous.continuousOn
    (hc.mono (image_subset_iff.mpr fun x _ => travel_nn x))
  have hv : travel 0 = 0 := by simp [travel]
  have hv1 : travel 1 ≤ 1 := by
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (ramp_sm.continuous.intervalIntegrable 0 1 (μ := volume))
      (intervalIntegrable_const (c := (1/4:ℝ))) (fun x _ => (ramp_range x).2)
    unfold travel
    rw [intervalIntegral.integral_const,smul_eq_mul] at hm
    linarith
  have iz : (∫ t in travel 1..1, D t) = 0 := by
    have eq : EqOn D (fun _ => 0) (uIcc (travel 1) 1) := by
      rw [uIcc_of_le hv1]
      intro t ht'
      exact sub_eq_zero.mpr (edge_done ((travel_done (by norm_num : (3/4:ℝ) ≤ 1)).trans ht'.1)).symm
    rw [intervalIntegral.integral_congr eq]
    simp
  have hI (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable D volume a b :=
    (hc.mono fun x hx => ha.trans hx.1).intervalIntegrable_of_Icc hab
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 _ le_rfl (travel_nn 1)) (hI _ _ (travel_nn 1) hv1)
  rw [iz,add_zero] at hj
  have hd : IntervalIntegrable (edge f h) volume 0 1 :=
    ((edge_cont g hh).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one
  rw [hv,hj] at hi
  change (∫ v in (0:ℝ)..1, edge f h (1-v) + ramp v * (D ∘ travel) v) = _
  rw [intervalIntegral.integral_add hw ((ramp_sm.continuous.mul ht).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  simp_rw [mul_comm (ramp _) ((D ∘ travel) _)]
  rw [hi]
  unfold D
  rw [intervalIntegral.integral_sub intervalIntegrable_const hd,intervalIntegral.integral_const,
    smul_eq_mul]
  ring

end MountainPasses.Ridge.Sector
