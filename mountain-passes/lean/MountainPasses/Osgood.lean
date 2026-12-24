import MountainPasses.Modulus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal

namespace MountainPasses

/-! Divergence under truncation and the second inequality of (2). -/

theorem interval_eq_lower {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Ioo a b)) (hn : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    (∫ r in a..b, g r) = (∫⁻ r in Ioo a b, ENNReal.ofReal (g r)).toReal := by
  rw [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioo).mono hn)
    (hc.aestronglyMeasurable measurableSet_Ioo)

def profile (ω : ℝ → ℝ) (M ε r : ℝ) := min (π * r / ε) (1 / (M * ω r))

namespace Modulus

variable {ω : ℝ → ℝ} (h : Modulus ω) {R a ε M : ℝ}
include h

theorem tail_finite (ha : 0 < a) :
    (∫⁻ r in Icc a 1, reciprocal ω r) < ⊤ := by
  calc
    _ ≤ ∫⁻ _ in Icc a 1, ENNReal.ofReal (1 / a) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le ha
        (ht.1.trans (h.id_le ⟨ha.le.trans ht.1, ht.2⟩)))
    _ < ⊤ := by
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem osgood_local (hdiv : osgood ω = ⊤) (hR : 0 < R) :
    (∫⁻ r in Ioo 0 R, reciprocal ω r) = ⊤ := by
  by_contra hn
  have hsub : Ioo (0:ℝ) 1 ⊆ Ioo 0 R ∪ Icc R 1 := by
    intro r hr
    exact (lt_or_ge r R).elim (fun hlt => Or.inl ⟨hr.1,hlt⟩)
      (fun hle => Or.inr ⟨hle,hr.2.le⟩)
  have hlt : osgood ω < ⊤ :=
    lt_of_le_of_lt ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _))
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hn, h.tail_finite hR⟩)
  exact hlt.ne hdiv

theorem truncation (hdiv : osgood ω = ⊤) (hR : 0 < R)
    {K : ℝ≥0∞} (hK : K < ⊤) : ∃ a > 0, K < ∫⁻ r in Ioo a R, reciprocal ω r := by
  let S := fun n : ℕ => Ioo (1 / ((n : ℝ) + 1)) R
  have hd : Directed (· ⊆ ·) S := by
    apply Monotone.directed_le
    intro i j hij
    exact Ioo_subset_Ioo (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (Nat.cast_le.mpr hij) _)) le_rfl
  have hU : (⋃ n, S n) = Ioo 0 R := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact ⟨lt_trans (by positivity) hn.1,hn.2⟩
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht.1
      exact mem_iUnion.mpr ⟨n,hn,ht.2⟩
  rw [← h.osgood_local hdiv hR, ← hU, setLIntegral_iUnion_of_directed _ hd] at hK
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hK
  exact ⟨_,by positivity,hn⟩

theorem reciprocal_continuous (ha : 0 ≤ a) (hR : R ≤ 1) :
    ContinuousOn (fun r => 1 / ω r) (Ioo a R) := by
  apply continuousOn_const.div (h.continuous.mono
    ((Ioo_subset_Ioo ha hR).trans Ioo_subset_Icc_self))
  exact fun r hr => (h.pos (ha.trans_lt hr.1) (hr.2.le.trans hR)).ne'

/-- The ordinary real integrals on [a,R] tend to +∞ as a decreases to 0. -/
theorem truncated_tendsto (hdiv : osgood ω = ⊤) (hR : 0 < R) (hR' : R ≤ 1) :
    Tendsto (fun a => ∫ r in a..R, 1 / ω r) (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  obtain ⟨b,hb,hbK⟩ := h.truncation hdiv hR (ENNReal.ofReal_lt_top (r := K))
  filter_upwards [Ioo_mem_nhdsGT hb, Ioo_mem_nhdsGT hR] with a hab har
  rw [interval_eq_lower har.2.le (h.reciprocal_continuous har.1.le hR')
    (fun r hr => div_nonneg zero_le_one (h.pos (har.1.trans hr.1) (hr.2.le.trans hR')).le)]
  have hfin : (∫⁻ r in Ioo a R, reciprocal ω r) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono_set
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hR'))) (h.tail_finite har.1)).ne
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (hbK.le.trans (lintegral_mono_set (Ioo_subset_Ioo hab.2.le le_rfl)))

theorem osgood_tendsto (hdiv : osgood ω = ⊤) (hR : 0 < R) (hR' : R ≤ 1) :
    Tendsto (fun ε => ∫ r in radius ω ε..R, 1 / ω r) (𝓝[>] 0) atTop :=
  (h.truncated_tendsto hdiv hR hR').comp h.radius_tendsto

theorem profile_eq_lower (hR : 0 < R) (hR' : R ≤ 1) (hM : 1 ≤ M) (hε : 0 < ε) :
    (∫ r in (0:ℝ)..R, profile ω M ε r) =
      (∫⁻ r in Ioo 0 R, ENNReal.ofReal (profile ω M ε r)).toReal := by
  have hm := lt_of_lt_of_le zero_lt_one hM
  have hp (r : ℝ) (hr : r ∈ Ioo 0 R) := h.pos hr.1 (hr.2.le.trans hR')
  apply interval_eq_lower hR.le
  · have h₁ : ContinuousOn (fun r => π * r / ε) (Ioo 0 R) :=
      (continuousOn_const.mul continuousOn_id).div_const ε
    have h₂ : ContinuousOn (fun r => 1 / (M * ω r)) (Ioo 0 R) :=
      continuousOn_const.div (continuousOn_const.mul (h.continuous.mono
        ((Ioo_subset_Ioo le_rfl hR').trans Ioo_subset_Icc_self)))
        (fun r hr => (mul_pos hm (hp r hr)).ne')
    exact h₁.inf h₂
  · intro r hr
    exact le_min (div_nonneg (mul_nonneg Real.pi_pos.le hr.1.le) hε.le)
      (div_nonneg zero_le_one (mul_pos hm (hp r hr)).le)

omit h in
theorem profile_finite (ω : ℝ → ℝ) (M : ℝ) (hR' : R ≤ 1) (hε : 0 < ε) :
    (∫⁻ r in Ioo 0 R, ENNReal.ofReal (profile ω M ε r)) ≠ ⊤ := by
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ in Ioo 0 R, ENNReal.ofReal (π * 1 / ε) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t ht
      exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ht.2.le.trans hR') Real.pi_pos.le) hε.le))
    _ < ⊤ := by
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The second bound in (2), with the exact inverse of U as lower endpoint. -/
theorem profile_bound (hR : 0 < R) (hR' : R ≤ 1) (hM : 1 ≤ M)
    (hε : 0 < ε) (hεR : ε < primitive ω R) :
    (1 / M) * (∫ r in radius ω ε..R, 1 / ω r) ≤
      ∫ r in (0:ℝ)..R, profile ω M ε r := by
  have hm := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨hρ,hρε⟩ := h.radius_spec hε (hεR.trans_le
    (h.primitive_strict.monotoneOn ⟨hR.le,hR'⟩ (right_mem_Icc.mpr zero_le_one) hR'))
  have hρR := h.radius_lt hR hR' hε hεR
  have hcomp : ENNReal.ofReal (1 / M) * (∫⁻ r in Ioo (radius ω ε) R, reciprocal ω r)
      ≤ ∫⁻ r in Ioo 0 R, ENNReal.ofReal (profile ω M ε r) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo hρ.1.le le_rfl))
    apply setLIntegral_mono' measurableSet_Ioo
    intro r hr
    have hr0 := hρ.1.trans hr.1
    have hr1 := hr.2.le.trans hR'
    have hw := h.pos hr0 hr1
    have hU : ε ≤ r * ω r := by
      rw [← hρε]
      exact (h.primitive_strict.monotoneOn (Ioo_subset_Icc_self hρ)
        ⟨hr0.le,hr1⟩ hr.1.le).trans (h.primitive_le ⟨hr0.le,hr1⟩)
    rw [reciprocal, ← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div]
    apply ENNReal.ofReal_le_ofReal
    apply le_min _ le_rfl
    rw [div_le_div_iff₀ (mul_pos hm hw) hε, one_mul]
    exact hU.trans (mul_le_mul
      (le_mul_of_one_le_left hr0.le (by linarith [Real.one_le_pi_div_two]))
      (le_mul_of_one_le_left hw.le hM) hw.le (mul_pos Real.pi_pos hr0).le)
  rw [h.profile_eq_lower hR hR' hM hε, interval_eq_lower hρR.le
    (h.reciprocal_continuous hρ.1.le hR') (fun r hr =>
      (div_pos one_pos (h.pos (hρ.1.trans hr.1) (hr.2.le.trans hR'))).le)]
  have ht := ENNReal.toReal_mono (profile_finite ω M hR' hε) hcomp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at ht

end Modulus
end MountainPasses
