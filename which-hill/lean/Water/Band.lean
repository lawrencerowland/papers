import Water.Slice

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! Integration, the sharp coefficient and the Lipschitz specialization. -/

variable {ω : ℝ → ℝ} {f : ℂ → ℝ} {P Q : ℂ} {s M ε b R : ℝ}

def J (ω : ℝ → ℝ) (u : ℝ) := ∫ r in u..1, 1 / ω r

theorem polar_integrated (h : Budget ω M f) (hw : Modulus ω)
    (hM : 0 < M) (hp : InteriorPass f P Q s) (hroom : Room f P Q s R)
    (hb : 0 < b) (hbR : b ≤ R) (hR : R ≤ 1)
    (he : 0 < ε) (hε : 256 * ε ≤ M * ω b * b) :
    ENNReal.ofReal (2*ε) *
      (∫⁻ r in Ioo b R, ENNReal.ofReal (4 / (32 * M * ω (r/32)))) ≤
    volume (band f s ε) := by
  obtain ⟨x,hx,hxs,hz,hs⟩ := two_sides h.cont h.c1 hp
  obtain ⟨hi,hP,hQ⟩ := hroom x hx hxs hz
  rw [polar_area x (band_measurable h.cont),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (show Ioo b R ⊆ Ioi (0:ℝ)
    from fun _ hr => hb.trans hr.1))
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  have hr0 := hb.trans hr.1
  have hr1 := hr.2.le.trans hR
  have hs' := hs r hr0 (hr.2.trans_le hP) (hr.2.trans_le hQ)
  apply slice_estimate h hw hM hx hz hs' hr0 hr1 ((sphere_subset_ball hr.2).trans hi) he
  have hw' := hw.mono ⟨hb.le,hbR.trans hR⟩ ⟨hr0.le,hr1⟩ hr.1.le
  exact hε.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw' hM.le)
    hr.1.le hb.le (mul_pos hM (hw.pos hr0 hr1)).le)

private theorem rescaled_integral (hw : Modulus ω) (hM : 0 < M)
    (hb : 0 < b) (hbR : b ≤ R) (hR : R ≤ 1) :
    4/M * (∫ t in b/32..R/32, 1/ω t) =
      (∫⁻ r in Ioo b R, ENNReal.ofReal (4 / (32 * M * ω (r/32)))).toReal := by
  have hω (r : ℝ) (hr : r ∈ Ioo b R) : 0 < ω (r/32) :=
    hw.pos (by linarith [hr.1]) (by linarith [hr.2])
  have hc : ContinuousOn (fun r => 4 / (32*M*ω (r/32))) (Ioo b R) := by
    apply continuousOn_const.div (continuousOn_const.mul
      (hw.continuous.comp (continuousOn_id.div_const 32) ?_))
    · exact fun r hr => (mul_pos (by positivity) (hω r hr)).ne'
    intro r hr
    change r/32 ∈ Icc (0:ℝ) 1
    constructor <;> linarith [hr.1,hr.2]
  rw [← interval_eq_lower hbR hc (fun r hr =>
    div_nonneg (by norm_num) (mul_pos (by positivity) (hω r hr)).le)]
  have hh : (fun r => 4 / (32 * M * ω (r/32))) =
      fun r => (4 / (32*M)) * (fun y => 1 / ω y) (r/32) := by
    funext r
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hh,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => 1 / ω t) (by norm_num : (32:ℝ) ≠ 0),smul_eq_mul]
  ring

/-- A uniform finite-scale estimate. All open bands are measured
in ordinary area divided by π. -/
theorem sharp_band (h : Budget ω M f) (hw : Modulus ω)
    (hM : 0 < M) (hp : InteriorPass f P Q s) (hroom : Room f P Q s R)
    (hb : 0 < b) (hbR : b ≤ R) (hR : R ≤ 1)
    (he : 0 < ε) (hε : 256 * ε ≤ M * ω b * b) :
    4/(π*M) * (∫ t in b/32..R/32, 1/ω t) ≤ density (law f) s ε := by
  have hm : volume (band f s ε) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show band f s ε ⊆ disc from inter_subset_left))
      disc_compact.measure_lt_top).ne
  have hl := ENNReal.toReal_mono hm (polar_integrated h hw hM hp hroom hb hbR hR he hε)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ← rescaled_integral hw hM hb hbR hR] at hl
  rw [density_area h.cont,le_div_iff₀ (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/π))

theorem inverse_band (h : Budget ω M f) (hw : Modulus ω)
    (hM : 0 < M) (hp : InteriorPass f P Q s) (hroom : Room f P Q s R)
    (hR : R ≤ 1) (he : 0 < ε) (he1 : ε/M < primitive ω 1)
    (hbR : 256 * radius ω (ε/M) ≤ R) :
    4/(π*M) * (∫ t in 8 * radius ω (ε/M)..R/32, 1/ω t) ≤ density (law f) s ε := by
  obtain ⟨hr,hr'⟩ := hw.radius_spec (div_pos he hM) he1
  let u := radius ω (ε/M)
  have hu : 0 < u := hr.1
  have hu1 : u ≤ 1 := hr.2.le
  have hle : ε/M ≤ u * ω u := hr'.symm.trans_le (hw.primitive_le ⟨hu.le,hu1⟩)
  rw [show 8 * radius ω (ε/M) = 256*u/32 by unfold u; ring]
  apply sharp_band h hw hM hp hroom (by positivity) hbR hR he
  have hmon := hw.mono ⟨hu.le,hu1⟩ ⟨by positivity,hbR.trans hR⟩
    (show u ≤ 256*u by linarith)
  apply le_trans (b := 256*(u*ω u*M))
  · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hM).mp hle) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hmon (mul_pos hM hu).le]

theorem id_modulus : Modulus (fun r => r) where
  continuous := continuousOn_id
  mono := monotone_id.monotoneOn _
  concave := concaveOn_id (convex_Icc _ _)
  zero := rfl
  one := rfl

theorem log_band (h : Budget (fun r => r) M f) (hM : 0 < M)
    (hp : InteriorPass f P Q s) (hroom : Room f P Q s R) (hR : R ≤ 1)
    (he : 0 < ε) (hε : 16 * Real.sqrt (ε/M) ≤ R) :
    2/(π*M) * Real.log (M*R^2/(256*ε)) ≤ density (law f) s ε := by
  let b := 16 * Real.sqrt (ε/M)
  have hb : 0 < b := by unfold b; positivity
  have hbR : b ≤ R := hε
  have hb2 : b^2 = 256 * ε / M := by
    unfold b
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hle : 256 * ε ≤ M*b*b := le_of_eq (by
    rw [mul_assoc, ← sq,hb2,mul_div_cancel₀ _ hM.ne'])
  have hn : (0:ℝ) ∉ uIcc (b/32) (R/32) := by
    rw [uIcc_of_le (by linarith)]
    exact fun h' => by linarith [h'.1]
  have hl := sharp_band h id_modulus hM hp hroom hb hbR hR he hle
  rw [integral_one_div hn] at hl
  rw [show M*R^2/(256*ε) = (R/32/(b/32))^2 by
    rw [div_pow,div_pow,div_pow,hb2]
    field_simp, Real.log_pow]
  norm_num
  exact le_trans (by ring_nf; exact le_rfl) hl

theorem int_recip (hw : Modulus ω) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun r => 1/ω r) volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.div
    (hw.continuous.mono (Icc_subset_Icc ha.le hb)) ?_)
  exact fun r hr => (hw.pos (ha.trans_le hr.1) (hr.2.trans hb)).ne'

theorem int_log (hw : Modulus ω) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, 1/ω t) ≤ Real.log (b/a) := by
  have hn : (0:ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h' => ha.not_ge h'.1
  rw [← integral_one_div hn]
  exact intervalIntegral.integral_mono_on hab (int_recip hw ha hab hb)
    (int_recip id_modulus ha hab hb) (fun r hr => one_div_le_one_div_of_le
      (ha.trans_le hr.1) (hw.id_le ⟨ha.le.trans hr.1,hr.2.trans hb⟩))

theorem cutoff_loss (hw : Modulus ω) {a : ℝ} (ha : 0 < a)
    (har : 8*a ≤ R/32) (hR : R ≤ 1) :
    J ω a - Real.log (256/R) ≤ ∫ t in 8*a..R/32, 1/ω t := by
  have h1 : a ≤ 8*a := by linarith
  have h2 : R/32 ≤ 1 := by linarith
  have h3 := har.trans h2
  have h4 : 0 < R/32 := by linarith
  have h5 : 0 < R := by linarith
  have htop := int_log hw h4 h2 le_rfl
  have hbot := int_log hw ha h1 h3
  have hsum : Real.log (8*a/a) + Real.log (1/(R/32)) = Real.log (256/R) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (int_recip hw ha h1 h3) (int_recip hw (by positivity) h3 le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
    (int_recip hw (by positivity) har h2) (int_recip hw h4 h2 le_rfl)]
  linarith

/-- Sharpening equation (2) up to a bounded additive term. -/
theorem additive_band (h : Budget ω M f) (hw : Modulus ω)
    (hM : 0 < M) (hp : InteriorPass f P Q s) (hroom : Room f P Q s R)
    (hR : R ≤ 1) (he : 0 < ε) (he1 : ε/M < primitive ω 1)
    (hbR : 256 * radius ω (ε/M) ≤ R) :
    4/(π*M) * (J ω (radius ω (ε/M)) - Real.log (256/R)) ≤ density (law f) s ε := by
  apply le_trans _ (inverse_band h hw hM hp hroom hR he he1 hbR)
  exact mul_le_mul_of_nonneg_left (cutoff_loss hw
    (hw.radius_spec (div_pos he hM) he1).1.1 (by linarith) hR) (by positivity)

end Water
