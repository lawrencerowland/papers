import MountainPasses.Circle
import MountainPasses.Polar
import MountainPasses.Density
import MountainPasses.Osgood
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient

namespace MountainPasses

/-! Normalization and the analytic part of Theorem 1. The disc carries ordinary
planar Lebesgue measure divided by π. The modulus estimate is needed only inside. -/

def area : Measure ℂ := (ENNReal.ofReal π)⁻¹ • volume.restrict disc
def law (f : ℂ → ℝ) := area.map f

theorem volume_disc : volume disc = ENNReal.ofReal π := by
  rw [disc, Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul]
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm.trans
    (congrArg ENNReal.ofReal NNReal.coe_real_pi)

instance area_probability : IsProbabilityMeasure area := by
  constructor
  rw [area, Measure.smul_apply, Measure.restrict_apply_univ, volume_disc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

instance law_finite (f : ℂ → ℝ) : IsFiniteMeasure (law f) :=
  Measure.isFiniteMeasure_map area f

variable {f : ℂ → ℝ} {P Q x : ℂ} {s ε M R : ℝ} {ω : ℝ → ℝ}

theorem measurable_height (hf : ContinuousOn f disc) : AEMeasurable f area :=
  (hf.aemeasurable disc_closed.measurableSet).smul_measure _

theorem law_probability (hf : ContinuousOn f disc) : IsProbabilityMeasure (law f) :=
  Measure.isProbabilityMeasure_map (measurable_height hf)

theorem density_area (hf : ContinuousOn f disc) (s ε : ℝ) :
    density (law f) s ε = (1 / π) * (volume (band f s ε)).toReal / (2 * ε) := by
  rw [density, Measure.real_def, law,
    Measure.map_apply_of_aemeasurable (measurable_height hf) measurableSet_ball,
    area, Measure.smul_apply, Measure.restrict_apply' disc_closed.measurableSet,
    inter_comm, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le, one_div]
  rfl

/-- The hypotheses needed for the obstruction. They allow arbitrary values off D.
The classical closed-disc hypotheses imply these via `Regular.of_closed`. -/
structure Regular (ω : ℝ → ℝ) (f : ℂ → ℝ) : Prop where
  cont : ContinuousOn f disc
  c1 : ContDiffOn ℝ 1 f inside
  grad : ∃ M : ℝ, ∀ x ∈ inside, ∀ y ∈ inside, dist x y ≤ 1 →
    ‖∇ f x - ∇ f y‖ ≤ M * ω (dist x y)

theorem Regular.of_closed (hc : ContDiffOn ℝ 1 f disc)
    (hg : ∃ M : ℝ, ∀ x ∈ disc, ∀ y ∈ disc, dist x y ≤ 1 →
      ‖gradientWithin f disc x - gradientWithin f disc y‖ ≤ M * ω (dist x y)) :
    Regular ω f := by
  obtain ⟨M,hM⟩ := hg
  refine ⟨hc.continuousOn, hc.mono inside_subset, M, ?_⟩
  intro x hx y hy hxy
  have h1 : disc ∈ 𝓝 x := mem_of_superset (inside_open.mem_nhds hx) inside_subset
  have h2 : disc ∈ 𝓝 y := mem_of_superset (inside_open.mem_nhds hy) inside_subset
  simpa only [gradientWithin, fderivWithin_of_mem_nhds h1, fderivWithin_of_mem_nhds h2,
    gradient] using hM x (inside_subset hx) y (inside_subset hy) hxy

/-- The circle lemma expressed with mathlib's gradient. -/
theorem circle_gradient (hf : ContinuousOn f disc) (hc : ContDiffOn ℝ 1 f inside)
    (h : InteriorPass f P Q s) :
    ∃ x ∈ inside, f x = s ∧ ∇ f x = 0 ∧
      ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ball x R ⊆ inside ∧
        ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s := by
  obtain ⟨x,hx,hxs,hg,hr⟩ := circle_lemma hf hc h
  exact ⟨x,hx,hxs,by rw [gradient,hg,map_zero],hr⟩

theorem Regular.circle_bound (hf : Regular ω f) (hw : Modulus ω)
    (h : InteriorPass f P Q s) :
    ∃ x ∈ inside, f x = s ∧ ∇ f x = 0 ∧ ∃ M R : ℝ, 1 ≤ M ∧ 0 < R ∧ R ≤ 1 ∧
      ball x R ⊆ inside ∧
      (∀ r ∈ Ioo 0 R, ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ M * ω r) ∧
      (∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s) := by
  obtain ⟨x,hx,hxs,hg,R,hR,hR',hi,hr⟩ := circle_gradient hf.cont hf.c1 h
  obtain ⟨M,hM⟩ := hf.grad
  refine ⟨x,hx,hxs,hg,max 1 M,R,le_max_left _ _,hR,hR',hi,?_,hr⟩
  intro r hrr y hy
  have h1 := hrr.2.le.trans hR'
  have hd := mem_sphere.mp hy
  have hl := hM y (hi (sphere_subset_ball hrr.2 hy)) x hx (hd.trans_le h1)
  rw [hg, sub_zero, hd, gradient, LinearIsometryEquiv.norm_map] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw.pos hrr.1 h1).le)

private theorem normalized_polar (hf : Regular ω f) (hw : Modulus ω)
    (hR : 0 < R) (hR' : R ≤ 1) (hM : 1 ≤ M) (hi : ball x R ⊆ inside)
    (hb : ∀ r ∈ Ioo 0 R, ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ M * ω r)
    (hl : ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s)
    (hε : 0 < ε) :
    (1 / π) * (∫ r in (0:ℝ)..R, profile ω M ε r) ≤ density (law f) s ε := by
  have hme : volume (band f s ε) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show band f s ε ⊆ disc from inter_subset_left))
      disc_compact.measure_lt_top).ne
  have hraw := polar_band hf.cont hf.c1 hi (k := fun r => M * ω r)
    (fun r hr => mul_pos (zero_lt_one.trans_le hM) (hw.pos hr.1 (hr.2.le.trans hR')))
    hb hl hε
  have hreal := ENNReal.toReal_mono hme hraw
  have he : 0 < 2 * ε := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal he.le] at hreal
  rw [density_area hf.cont, hw.profile_eq_lower hR hR' hM hε, le_div_iff₀ he,
    mul_assoc, mul_comm _ (2 * ε)]
  exact mul_le_mul_of_nonneg_left hreal (by positivity)

/-- Both inequalities of (2), for fixed M, R and all sufficiently small ε. -/
theorem equation_two (hf : Regular ω f) (hw : Modulus ω) (h : InteriorPass f P Q s) :
    ∃ M R : ℝ, 1 ≤ M ∧ 0 < R ∧ R ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < primitive ω R →
        (1 / π) * (∫ r in (0:ℝ)..R, min (π * r / ε) (1 / (M * ω r))) ≤
          density (law f) s ε ∧
        (1 / (π * M)) * (∫ r in radius ω ε..R, 1 / ω r) ≤
          (1 / π) * (∫ r in (0:ℝ)..R, min (π * r / ε) (1 / (M * ω r))) := by
  obtain ⟨x,_,_,_,M,R,hM,hR,hR',hi,hb,hl⟩ := hf.circle_bound hw h
  refine ⟨M,R,hM,hR,hR',fun ε hε hεR =>
    ⟨normalized_polar hf hw hR hR' hM hi hb hl hε,?_⟩⟩
  rw [← one_div_mul_one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.profile_bound hR hR' hM hε hεR) (by positivity)

/-- The local density conclusion of Theorem 1. -/
theorem infinite_density (hf : Regular ω f) (hw : Modulus ω) (hdiv : osgood ω = ⊤)
    (h : InteriorPass f P Q s) : Tendsto (density (law f) s) (𝓝[>] 0) atTop := by
  obtain ⟨M,R,hM,hR,hR',hb⟩ := equation_two hf hw h
  have hpos : 0 < 1 / (π * M) := div_pos one_pos (mul_pos Real.pi_pos (one_pos.trans_le hM))
  refine tendsto_atTop_mono' _ ?_ ((hw.osgood_tendsto hdiv hR hR').const_mul_atTop hpos)
  filter_upwards [Ioo_mem_nhdsGT (hw.primitive_pos hR hR')] with ε he
  exact (hb ε he.1 he.2).2.trans (hb ε he.1 he.2).1

end MountainPasses
