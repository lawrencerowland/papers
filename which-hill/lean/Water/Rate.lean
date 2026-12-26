import Water.Survey

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! Quantitative pass-height estimates for one common survey. -/

variable {ω A : ℝ → ℝ} {M R ε δ a b r : ℝ}
  {T : Set ℝ} {P Q : ℂ} {S : Set C(disc,ℝ)} {F G : C(disc,ℝ)}

theorem lower_scale (hw : Modulus ω) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : a * ω b ≤ ω (a*b) := by
  have hc := hw.concave.2 (left_mem_Icc.mpr zero_le_one) hb
    (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
  simpa only [smul_eq_mul,hw.zero,mul_zero,zero_add] using hc

theorem J_mono (hw : Modulus ω) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    J ω b ≤ J ω a := by
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (int_recip hw ha hab hb) (int_recip hw (ha.trans_le hab) hb le_rfl)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hab (fun _ h =>
    div_nonneg zero_le_one (hw.pos (ha.trans_le h.1) (h.2.trans hb)).le))

theorem J_product (hw : Modulus ω) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) : J ω (a*b) ≤ J ω a + J ω b := by
  have hs : a*b ≤ a := mul_le_of_le_one_right ha.le hb'
  have hp : 0 < a*b := mul_pos ha hb
  have hint : IntervalIntegrable (fun r => 1/ω (a*r)) volume b 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb' (continuousOn_const.div
      (hw.continuous.comp (continuousOn_const.mul continuousOn_id) ?_) ?_)
    · intro r hr
      exact ⟨(mul_pos ha (hb.trans_le hr.1)).le,
        (mul_le_of_le_one_right ha.le hr.2).trans ha'⟩
    intro r hr
    exact (hw.pos (mul_pos ha (hb.trans_le hr.1))
      ((mul_le_of_le_one_right ha.le hr.2).trans ha')).ne'
  have hcomp : (∫ r in b..1, a * (1/ω (a*r))) ≤ J ω b := by
    apply intervalIntegral.integral_mono_on hb' (hint.const_mul a) (int_recip hw hb hb' le_rfl)
    intro r hr
    have hr0 := hb.trans_le hr.1
    have hapos := hw.pos (mul_pos ha hr0) ((mul_le_of_le_one_right ha.le hr.2).trans ha')
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hapos (hw.pos hr0 hr.2),one_mul]
    exact lower_scale hw ⟨ha.le,ha'⟩ ⟨hr0.le,hr.2⟩
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    (fun r => 1/ω r) ha.ne',smul_eq_mul,mul_one,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at hcomp
  unfold J at *
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (int_recip hw hp hs ha') (int_recip hw ha ha' le_rfl)]
  linarith

theorem J_sqrt (hw : Modulus ω) (he : 0 < ε) (he' : ε ≤ 1) :
    J ω ε / 2 ≤ J ω (Real.sqrt ε) := by
  have hs := Real.sqrt_pos.mpr he
  have ht := Real.sqrt_le_one.mpr he'
  have hh := J_product hw hs ht hs ht
  rw [← sq,Real.sq_sqrt he.le] at hh
  linarith

def threshold (ω : ℝ → ℝ) (M R ε : ℝ) :=
  4/(π*M) * (J ω ε / 2 - J ω (R/32))

theorem general_cost (h : Family ω M R P Q S) (hw : Modulus ω) (hM : 1 ≤ M)
    (hR : R ≤ 1) (he : 0 < ε) (hε : 32 * Real.sqrt ε ≤ R) :
    Cost S P Q ε (threshold ω M R ε) := by
  intro F hF
  obtain ⟨hp,hb,hr⟩ := h.2 F hF
  let b := 32 * Real.sqrt ε
  have h0 : 0 < b := by unfold b; positivity
  have h1 : b ≤ 1 := hε.trans hR
  have h2 : 256 * ε ≤ M * ω b * b := by
    have hbound : b ≤ M * ω b := (hw.id_le ⟨h0.le,h1⟩).trans
      (le_mul_of_one_le_left (hw.pos h0 h1).le hM)
    apply le_trans _ (mul_le_mul_of_nonneg_right hbound h0.le)
    rw [← sq,show b = 32 * Real.sqrt ε from rfl,mul_pow,Real.sq_sqrt he.le]
    linarith
  have hM' := one_pos.trans_le hM
  apply le_trans _ (sharp_band hb hw hM' hp hr h0 hε hR he h2)
  unfold threshold
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he' : ε ≤ 1 := Real.sqrt_le_one.mp (by linarith)
  have hl : Real.sqrt ε ≤ R/32 := by linarith
  have hu : R/32 ≤ 1 := by linarith
  have ht := Real.sqrt_pos.mpr he
  rw [show b/32 = Real.sqrt ε by unfold b; ring]
  apply sub_le_iff_le_add.mpr
  unfold J
  rw [intervalIntegral.integral_add_adjacent_intervals
    (int_recip hw ht hl hu) (int_recip hw (ht.trans_le hl) hu le_rfl)]
  exact J_sqrt hw he he'

/-- The exact finite-error formula, specialized to a Lipschitz gradient.
Any positive bandwidth with positive denominator is allowed. -/
theorem logarithmic (h : Family (fun r => r) M R P Q S) (hs : Survey S A T δ)
    (hM : 0 < M) (hR : R ≤ 1) (he : 0 < ε) (hε : 16 * Real.sqrt (ε/M) ≤ R)
    (hD : δ/ε < 2/(π*M) * Real.log (M*R^2/(256*ε)))
    (hF : F ∈ S) (hG : G ∈ S)
    (hall : Icc (passMap P Q F-ε) (passMap P Q G+ε) ⊆ T) :
    passMap P Q G - passMap P Q F <
      1 / (2/(π*M) * Real.log (M*R^2/(256*ε)) - δ/ε) := by
  apply sweep h hs _ he hD hF hG hall
  intro H hH
  obtain ⟨hp,hb,hr⟩ := h.2 H hH
  exact log_band hb hM hp hr hR he hε

theorem margin (hM : 0 < M) (hJ : 4*J ω (R/32) + π*M < J ω ε) :
    J ω ε / (π*M) < threshold ω M R ε - 1 := by
  have hp := mul_pos Real.pi_pos hM
  unfold threshold
  field_simp
  linarith

theorem J_pos_threshold (hw : Modulus ω) (hM : 0 < M)
    (hR : 0 < R) (hR' : R ≤ 1) (hJ : 4*J ω (R/32) + π*M < J ω ε) :
    0 < J ω ε := by
  have hle : R/32 ≤ 1 := by linarith
  have hh : 0 ≤ J ω (R/32) := intervalIntegral.integral_nonneg hle (fun _ hx =>
    div_nonneg zero_le_one (hw.pos (lt_of_lt_of_le (by positivity) hx.1) hx.2).le)
  linarith [mul_pos Real.pi_pos hM]

/-- Coarse but uniform. At every sufficiently small positive accuracy δ
the width is less than π M / J(δ). The reference can vary with δ. -/
theorem noisy (h : Family ω M R P Q S) (hw : Modulus ω)
    (hs : Survey S A T δ) (hM : 1 ≤ M) (hR : R ≤ 1) (hd : 0 < δ)
    (hr : 32 * Real.sqrt δ ≤ R) (hJ : 4*J ω (R/32) + π*M < J ω δ)
    (hF : F ∈ S) (hG : G ∈ S)
    (hall : Icc (passMap P Q F-δ) (passMap P Q G+δ) ⊆ T) :
    passMap P Q G - passMap P Q F < π*M / J ω δ := by
  have hm := one_pos.trans_le hM
  have hj := J_pos_threshold hw hm (lt_of_lt_of_le (by positivity) hr) hR hJ
  have hlow := margin hm hJ
  have hcost := general_cost h hw hM hR hd hr
  have hD : δ/δ < threshold ω M R δ := by
    rw [div_self hd.ne']
    linarith [div_pos hj (mul_pos Real.pi_pos hm)]
  apply lt_trans (sweep h hs hcost hd hD hF hG hall)
  rw [div_self hd.ne',div_lt_div_iff₀ (lt_of_lt_of_le
    (div_pos hj (mul_pos Real.pi_pos hm)) hlow.le) hj,one_mul,mul_comm]
  exact (div_lt_iff₀ (mul_pos Real.pi_pos hm)).mp hlow

/-- Finite exact data. Mesh 2ε needs just m+1 readings. -/
theorem sampled (h : Family ω M R P Q S) (hw : Modulus ω)
    {m : ℕ} (hs : Survey S A (grid m (2*ε)) 0) (hM : 1 ≤ M) (hR : R ≤ 1)
    (he : 0 < ε) (hr : 32 * Real.sqrt ε ≤ R) (hJ : 4*J ω (R/32) + π*M < J ω ε)
    (hF : F ∈ S) (hG : G ∈ S)
    (ha : ε ≤ passMap P Q F) (hb : passMap P Q G + ε ≤ m * (2*ε)) :
    passMap P Q G - passMap P Q F < 2*ε + π*M / J ω ε := by
  have hm := one_pos.trans_le hM
  have hj := J_pos_threshold hw hm (lt_of_lt_of_le (by positivity) hr) hR hJ
  have hlow : J ω ε / (π*M) < threshold ω M R ε := by linarith [margin hm hJ]
  have hcost := general_cost h hw hM hR he hr
  have hD : 0/ε < threshold ω M R ε := by
    rw [zero_div]
    exact (div_pos hj (mul_pos Real.pi_pos hm)).trans hlow
  apply lt_trans (grid_sweep h hs hcost he hD hF hG ha hb)
  apply add_lt_add_left
  rw [zero_div,sub_zero,div_lt_div_iff₀
    ((div_pos hj (mul_pos Real.pi_pos hm)).trans hlow) hj,one_mul,mul_comm]
  exact (div_lt_iff₀ (mul_pos Real.pi_pos hm)).mp hlow

theorem eventually_small (hw : Modulus ω) (hdiv : osgood ω = ⊤)
    (hR : 0 < R) (M : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ 32 * Real.sqrt δ ≤ R ∧
      4*J ω (R/32)+π*M < J ω δ := by
  have ht : Tendsto (J ω) (𝓝[>] 0) atTop := hw.truncated_tendsto hdiv one_pos le_rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (R/32)^2 by positivity),
    ht.eventually (eventually_gt_atTop (4*J ω (R/32)+π*M))] with δ hδ hJ
  have hr := Real.sqrt_le_iff.mpr (show 0 ≤ R/32 ∧ δ ≤ (R/32)^2 from
    ⟨by positivity,hδ.2.le⟩)
  exact ⟨hδ.1,by linarith,hJ⟩

/-- Uniformity over the survey, the family and the two named summits.
The modulus, its multiplier and the available testing radius stay fixed. -/
theorem uniform_rate (hw : Modulus ω) (hdiv : osgood ω = ⊤)
    (hM : 1 ≤ M) (hR : 0 < R) (hR' : R ≤ 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (P Q : ℂ) (S : Set C(disc,ℝ)) (A : ℝ → ℝ),
      Family ω M R P Q S → Survey S A univ δ →
      ∀ F ∈ S, ∀ G ∈ S, |passMap P Q G - passMap P Q F| < π*M / J ω δ := by
  filter_upwards [eventually_small hw hdiv hR M] with δ hd
  intro P Q S A h hs F hF G hG
  rw [abs_lt,neg_lt,neg_sub]
  exact ⟨noisy h hw hs hM hR' hd.1 hd.2.1 hd.2.2 hG hF (subset_univ _),
    noisy h hw hs hM hR' hd.1 hd.2.1 hd.2.2 hF hG (subset_univ _)⟩

end Water
