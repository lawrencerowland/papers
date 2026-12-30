import Missing.Halving
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! What breaks down as the height falls? Along a fixed physical
segment through the pass, a sharp corner appears in the uniform limit. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

namespace Plan
variable (P : Plan E)

def width := min (1/8) (P.k*min P.q (1/8)/P.D₀)
def steepness := (P.M-P.m)*P.D₀/P.k
def sharp (y : ℝ) := P.m - P.steepness*|y|
def error (r : ℝ) := (P.M-P.m)*(2*P.h r + smoothTransition r)

theorem width_pos : 0 < P.width :=
  lt_min (by norm_num) (div_pos (mul_pos P.kpos (lt_min P.qpos (by norm_num))) P.Dpos)
theorem steep_pos : 0 < P.steepness :=
  div_pos (mul_pos (sub_pos.mpr P.gap) P.Dpos) P.kpos

theorem corner : ¬ DifferentiableAt ℝ P.sharp 0 := by
  intro hd
  have he : (fun y => (P.m-P.sharp y)/P.steepness) = (abs : ℝ → ℝ) := by
    funext y
    rw [sharp, sub_sub_cancel,mul_div_cancel_left₀ _ P.steep_pos.ne']
  exact not_differentiableAt_abs_zero (he ▸ (hd.const_sub _).div_const P.steepness)

theorem error_zero : P.error 0 = 0 := by
  rw [error,P.start 0 le_rfl,smoothTransition.zero_of_nonpos le_rfl]
  ring
theorem error_cont : Continuous P.error := continuous_const.mul
  ((continuous_const.mul P.smooth.continuous).add smoothTransition.continuous)

end Plan

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

theorem R_error (hv : |v| ≤ P.k/8) :
    W.R v + |v|/P.k ∈ Icc 0 (2*W.z + smoothTransition W.r) := by
  have he : W.R (-|v|) = W.R v := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h,W.R_even]
    rw [abs_of_nonpos h,neg_neg]
  have ht : W.τ/P.k ≤ W.z + smoothTransition W.r := by
    rw [τ,t,mul_div_cancel_left₀ _ P.kpos.ne']
    exact add_le_add le_rfl (smoothTransition.monotone (sub_le_self _ W.hp.1.le))
  have hp := W.τpos
  have hk := P.kpos
  rw [← he, W.R_left (neg_nonpos.mpr (abs_nonneg _))]
  rcases le_total W.τ |v| with h|h
  · rw [W.up_low (by linarith),W.N_near (by linarith),
      show (-|v|+W.τ)/P.k + |v|/P.k = W.τ/P.k by ring]
    exact ⟨(div_pos hp hk).le,by linarith [W.zpos]⟩
  rw [W.up_high (by linarith)]
  have hc := W.C_range (show -|v| + W.τ ∈ Icc 0 W.τ from
    ⟨by linarith,by linarith [abs_nonneg v]⟩)
  exact ⟨add_nonneg hc.1 (div_nonneg (abs_nonneg _) hk.le),
    by linarith [hc.2,div_le_div_of_nonneg_right h hk.le]⟩

theorem section_error (hy : |y| ≤ P.width) :
    dist (P.sharp y) (W.hill (0,y)) ≤ P.error W.r := by
  have hh := le_min_iff.mp hy
  have ht : ((0:ℝ),y) ∈ central :=
    ⟨by norm_num,by linarith [(abs_le.mp hh.1).1],by linarith [(abs_le.mp hh.1).2]⟩
  have hm : |P.D₀*y| ≤ P.k*min P.q (1/8) := by
    rw [abs_mul,abs_of_pos P.Dpos,mul_comm]
    exact (le_div_iff₀ P.Dpos).mp hh.2
  have he := W.R_error (v := P.D₀*y)
    (hm.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) P.kpos.le).trans_eq (by ring)))
  have hl : |P.D₀*y|/P.k ≤ P.q := by
    rw [div_le_iff₀ P.kpos,mul_comm P.q]
    exact hm.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) P.kpos.le)
  rw [W.first_core ht (by norm_num),mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    P.Φ_scale (by linarith [he.1]) (by linarith [W.R_ceiling (P.D₀*y),W.zle,P.δpos])]
  have heq : P.metres (W.R (P.D₀*y)) - P.sharp y =
      (P.M-P.m)*(W.R (P.D₀*y) + |P.D₀*y|/P.k) := by
    rw [Source.metres,Plan.sharp,Plan.steepness,abs_mul,abs_of_pos P.Dpos]
    ring
  rw [dist_comm,Real.dist_eq,heq,abs_of_nonneg
    (mul_nonneg (sub_pos.mpr P.gap).le he.1)]
  exact mul_le_mul_of_nonneg_left he.2 (sub_pos.mpr P.gap).le

end Cut

theorem cut_limit {P : Plan E} (W : ℕ → Cut P)
    (h : Tendsto (fun n => bestPass (W n).hill) atTop (𝓝 P.m)) :
    Tendsto (fun n => (W n).r) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans (W n).hr.1),?_⟩
  intro b hb
  let v := min b (1/2)
  have hp : 0 < v := lt_min hb (by norm_num)
  have hs : P.m < P.metres (P.h v) := lt_add_of_pos_right _
    (mul_pos (sub_pos.mpr P.gap) (P.toSource.pos hp (min_le_right ..)))
  filter_upwards [h.eventually (gt_mem_nhds hs)] with n hn
  change bestPass (W n).hill < P.metres (P.h v) at hn
  rw [(W n).pass, Cut.z,Source.metres,Source.metres] at hn
  have hh := lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hn) (sub_pos.mpr P.gap).le
  exact (lt_of_not_ge (fun h' => hh.not_ge (P.mono h'))).trans_le (min_le_left ..)

theorem section_limit {P : Plan E} (W : ℕ → Cut P)
    (h : Tendsto (fun n => bestPass (W n).hill) atTop (𝓝 P.m)) :
    TendstoUniformlyOn (fun n y => (W n).hill (0,y)) P.sharp atTop
      (Icc (-P.width) P.width) := by
  have hh := (P.error_cont.continuousAt (x := 0)).tendsto.comp (cut_limit W h)
  rw [P.error_zero] at hh
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn
  intro y hy
  exact ((W n).section_error (abs_le.mpr hy)).trans_lt hn

end Missing
