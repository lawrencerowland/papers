import Missing.Clocks

/-! Smooth monotone interpolation. Only values where both profiles are
active need to be ordered. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

def mix (a b : ℝ) (F G : ℝ → ℝ) (x : ℝ) := F x + ramp a b x * (G x - F x)

variable {a b x : ℝ} {F G : ℝ → ℝ}

theorem mix_low (h : a < b) (hx : x ≤ a) : mix a b F G x = F x := by
  rw [mix,before h hx,zero_mul,add_zero]

theorem mix_high (h : a < b) (hx : b ≤ x) : mix a b F G x = G x := by
  rw [mix,after h hx,one_mul,add_sub_cancel]

theorem mix_left (h : a < b) (hx : x < a) : mix a b F G =ᶠ[𝓝 x] F := by
  filter_upwards [ge_mem_nhds hx] with t ht using mix_low h ht

theorem mix_right (h : a < b) (hx : b < x) : mix a b F G =ᶠ[𝓝 x] G := by
  filter_upwards [le_mem_nhds hx] with t ht using mix_high h ht

@[fun_prop] theorem mix_smooth (a b : ℝ) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (mix a b F G) :=
  hf.add ((ramp_smooth a b).mul (hg.sub hf))

theorem ramp_monotone (h : a < b) : Monotone (ramp a b) :=
  fun _ _ huv => smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right huv _) (sub_nonneg.mpr h.le))

theorem ramp_speed (a b x : ℝ) :
    deriv (ramp a b) x = deriv smoothTransition ((x-a)/(b-a)) * (1/(b-a)) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (((hs.differentiable (by simp) ((x-a)/(b-a))).hasDerivAt).comp x
    (((hasDerivAt_id' x).sub_const a).div_const (b-a))).deriv

theorem mix_deriv (a b : ℝ) (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    deriv (mix a b F G) x = (1-ramp a b x) * deriv F x + ramp a b x * deriv G x +
      deriv (ramp a b) x * (G x-F x) := by
  have hh := (hf.hasDerivAt.add (((ramp_smooth a b).differentiable (by simp) x).hasDerivAt.mul
    (hg.hasDerivAt.sub hf.hasDerivAt))).deriv
  exact hh.trans (by simp only [Pi.sub_apply]; ring)

theorem mix_increasing (hab : a < b) (hf : DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ G x) (h₁ : 0 < deriv F x) (h₂ : 0 < deriv G x)
    (he : F x ≤ G x) : 0 < deriv (mix a b F G) x := by
  rw [mix_deriv a b hf hg]
  apply add_pos_of_pos_of_nonneg _
    (mul_nonneg (ramp_monotone hab).deriv_nonneg (sub_nonneg.mpr he))
  have hl : 0 ≤ ramp a b x := smoothTransition.nonneg _
  have hh : ramp a b x ≤ 1 := smoothTransition.le_one _
  rcases hl.eq_or_lt with h|h
  · rw [← h]; simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hh) h₁.le) (mul_pos h h₂)

theorem mix_decreasing (hab : a < b) (hf : DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ G x) (h₁ : deriv F x < 0) (h₂ : deriv G x < 0)
    (he : G x ≤ F x) : deriv (mix a b F G) x < 0 := by
  rw [mix_deriv a b hf hg]
  apply add_neg_of_neg_of_nonpos _
    (mul_nonpos_of_nonneg_of_nonpos (ramp_monotone hab).deriv_nonneg (sub_nonpos.mpr he))
  have hl : 0 ≤ ramp a b x := smoothTransition.nonneg _
  have hh : ramp a b x ≤ 1 := smoothTransition.le_one _
  rcases hl.eq_or_lt with h|h
  · rw [← h]; simpa
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h₁.le) (mul_neg_of_pos_of_neg h h₂)

theorem inverse_smooth (hf : ContDiff ℝ ∞ F) (hd : ∀ u, 0 < deriv F u)
    (hs : Function.Surjective F) : ContDiff ℝ ∞ (Function.invFun F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  obtain ⟨u,rfl⟩ := hs w
  exact read_smooth hf.contDiffAt (hd u).ne' (contDiffAt_id (x := u))
    (Eventually.of_forall (Function.leftInverse_invFun (strictMono_of_deriv_pos hd).injective))

theorem inverse_moves (hf : ContDiff ℝ ∞ F) (hd : ∀ u, 0 < deriv F u)
    (hs : Function.Surjective F) (w : ℝ) : deriv (Function.invFun F) w ≠ 0 := by
  obtain ⟨u,rfl⟩ := hs w
  exact read_speed (hf.differentiable (by simp) u)
    ((inverse_smooth hf hd hs).differentiable (by simp) _)
    (H := id) (Eventually.of_forall (Function.leftInverse_invFun
      (strictMono_of_deriv_pos hd).injective)) (by simp)

end Missing
