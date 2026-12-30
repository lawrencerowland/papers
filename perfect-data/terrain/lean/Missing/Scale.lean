import Missing.Patch

/-! Calibration of heights. Positive everywhere, strictly positive derivative,
exact scale on a neighbourhood of the interval [0,1]. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

namespace Plan
variable {E : Set ℝ} (P : Plan E) {z : ℝ}

def q := P.m/3200
def δ := (800-P.M)/6400
def rate := (800-P.M)/(2*P.B₀)
def bottomLine (z : ℝ) := P.m/4 * exp z
def topLine (z : ℝ) := 800+P.rate*(z-P.B₀)
def lowerMap := mix (-2*P.q) (-P.q) P.bottomLine P.metres
def Φ := mix (1+P.δ) (1+2*P.δ) P.lowerMap P.topLine

theorem qpos : 0 < P.q := by unfold q; linarith [P.hm]
theorem δpos : 0 < P.δ := by unfold δ; linarith [P.hM]
theorem δsmall : P.δ ≤ 1/8 := by unfold δ; linarith [P.hm,P.gap]
theorem rate_pos : 0 < P.rate :=
  div_pos (sub_pos.mpr P.hM) (by linarith [P.tall])

theorem bottom_smooth : ContDiff ℝ ∞ P.bottomLine := contDiff_const.mul contDiff_exp
theorem scale_smooth : ContDiff ℝ ∞ P.metres := contDiff_const.add (contDiff_const.mul contDiff_id)
theorem top_smooth : ContDiff ℝ ∞ P.topLine :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
theorem lower_smooth : ContDiff ℝ ∞ P.lowerMap := mix_smooth _ _ P.bottom_smooth P.scale_smooth
theorem Φ_smooth : ContDiff ℝ ∞ P.Φ := mix_smooth _ _ P.lower_smooth P.top_smooth

theorem bottom_speed (z : ℝ) : 0 < deriv P.bottomLine z := by
  have he := ((Real.hasDerivAt_exp z).const_mul (P.m/4)).deriv
  rw [show deriv P.bottomLine z = _ from he]
  exact mul_pos (by linarith [P.hm]) (exp_pos _)

theorem scale_speed (z : ℝ) : 0 < deriv P.metres z := by
  have hh := (((hasDerivAt_id' z).const_mul (P.M-P.m)).const_add P.m).deriv
  rw [show deriv P.metres z = _ from hh,mul_one]
  exact sub_pos.mpr P.gap

theorem top_speed (z : ℝ) : 0 < deriv P.topLine z := by
  have hh := ((((hasDerivAt_id' z).sub_const P.B₀).const_mul P.rate).const_add 800).deriv
  rw [show deriv P.topLine z = _ from hh,mul_one]
  exact P.rate_pos

theorem lower_speed (z : ℝ) : 0 < deriv P.lowerMap z := by
  have hab : -2*P.q < -P.q := by linarith [P.qpos]
  rcases lt_or_ge z (-2*P.q) with h|h
  · rw [(show P.lowerMap =ᶠ[𝓝 z] P.bottomLine from mix_left hab h).deriv_eq]
    exact P.bottom_speed _
  rcases lt_or_ge (-P.q) z with h'|h'
  · rw [(show P.lowerMap =ᶠ[𝓝 z] P.metres from mix_right hab h').deriv_eq]
    exact P.scale_speed _
  refine mix_increasing hab (P.bottom_smooth.differentiable (by simp) _)
    (P.scale_smooth.differentiable (by simp) _) (P.bottom_speed _) (P.scale_speed _) ?_
  have ht := Real.exp_le_one_iff.mpr (show z ≤ 0 by linarith [P.qpos])
  have hb : P.bottomLine z ≤ P.m/4 := mul_le_of_le_one_right (by linarith [P.hm]) ht
  unfold Source.metres
  unfold q at h
  nlinarith [P.hm,P.hM,P.gap]

theorem Φ_speed (z : ℝ) : 0 < deriv P.Φ z := by
  have hab : 1+P.δ < 1+2*P.δ := by linarith [P.δpos]
  rcases lt_or_ge z (1+P.δ) with h|h
  · rw [(show P.Φ =ᶠ[𝓝 z] P.lowerMap from mix_left hab h).deriv_eq]
    exact P.lower_speed _
  rcases lt_or_ge (1+2*P.δ) z with h'|h'
  · rw [(show P.Φ =ᶠ[𝓝 z] P.topLine from mix_right hab h').deriv_eq]
    exact P.top_speed _
  refine mix_increasing hab (P.lower_smooth.differentiable (by simp) _)
    (P.top_smooth.differentiable (by simp) _) (P.lower_speed _) (P.top_speed _) ?_
  have hb : P.rate*P.B₀ = (800-P.M)/2 := by
    have hp : 0 < P.B₀ := by linarith [P.tall]
    unfold rate
    field_simp
  have hz : 0 ≤ z := by linarith [P.δpos]
  rw [lowerMap,mix_high (by linarith [P.qpos]) (by linarith [P.qpos])]
  unfold Source.metres topLine
  unfold δ at h'
  nlinarith [P.hm,P.hM,P.gap, mul_nonneg P.rate_pos.le hz,
    mul_le_mul_of_nonneg_left h' (sub_pos.mpr P.gap).le,
    mul_nonneg (sub_pos.mpr P.hM).le (sub_pos.mpr P.hM).le,
    mul_nonneg (sub_pos.mpr P.hM).le P.hm.le]

theorem Φ_strict : StrictMono P.Φ := strictMono_of_deriv_pos P.Φ_speed
theorem Φ_scale (hl : -P.q ≤ z) (hr : z ≤ 1+P.δ) : P.Φ z = P.metres z := by
  rw [Φ,mix_low (by linarith [P.δpos]) hr,lowerMap,mix_high (by linarith [P.qpos]) hl]
theorem Φ_core (hz : z ∈ Icc (0:ℝ) 1) : P.Φ z = P.metres z :=
  P.Φ_scale (by linarith [P.qpos,hz.1]) (by linarith [P.δpos,hz.2])
theorem Φ_zero : P.Φ 0 = P.m := by
  rw [P.Φ_core (by norm_num),Source.metres,mul_zero,add_zero]
theorem Φ_top : P.Φ P.B₀ = 800 := by
  rw [Φ,mix_high (by linarith [P.δpos]) (by linarith [P.tall,P.δsmall]),topLine]
  ring

theorem Φ_pos (z : ℝ) : 0 < P.Φ z := by
  have h (v : ℝ) (hv : v ≤ -2*P.q) : 0 < P.Φ v := by
    rw [Φ,mix_low (by linarith [P.δpos]) (by linarith [P.δpos,P.qpos]),
      lowerMap,mix_low (by linarith [P.qpos]) hv,bottomLine]
    exact mul_pos (by linarith [P.hm]) (exp_pos _)
  rcases le_total z (-2*P.q) with hz|hz
  · exact h _ hz
  exact (h _ le_rfl).trans_le (P.Φ_strict.monotone hz)

end Plan

end Missing
