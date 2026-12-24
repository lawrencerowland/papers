import MountainPasses.Saddle
import MountainPasses.Upper

noncomputable section
open Set Metric Filter Topology MeasureTheory Asymptotics
open scoped Real ENNReal Gradient

namespace MountainPasses


/-- The common comparison function in (2) and (3), with upper endpoint 1. -/
def cutoff (ω : ℝ → ℝ) (ε : ℝ) := ∫ r in radius ω ε..1, 1 / ω r

variable {ω : ℝ → ℝ} (h : Modulus ω)
include h

theorem reciprocal_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun r => 1 / ω r) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply continuousOn_const.div (h.continuous.mono (Icc_subset_Icc ha.le hb))
  exact fun t ht => (h.pos (ha.trans_le ht.1) (ht.2.trans hb)).ne'

/-- Every interior pass has the same lower comparison scale. The finite tail from
R to 1 is absorbed only after the integral up to R is large enough. -/
theorem lower_order {f : ℂ → ℝ} {s : ℝ} {P Q : ℂ} (hdiv : osgood ω = ⊤)
    (hf : Regular ω f) (hp : InteriorPass f P Q s) :
    cutoff ω =O[𝓝[>] 0] density (law f) s := by
  obtain ⟨M,R,hM,hR,hR',hB⟩ := equation_two hf h hp
  have hpm := mul_pos Real.pi_pos (zero_lt_one.trans_le hM)
  refine isBigO_iff.mpr ⟨2 * (π * M),?_⟩
  filter_upwards [Ioo_mem_nhdsGT (h.primitive_pos hR hR'),
    h.radius_tendsto.eventually (Ioo_mem_nhdsGT hR),
    (h.osgood_tendsto hdiv hR hR').eventually
      (eventually_ge_atTop (∫ r in R..1, 1 / ω r)),
    (h.osgood_tendsto hdiv one_pos le_rfl).eventually (eventually_ge_atTop 0)]
    with ε hε hρ htail hnn
  have hlow := (hB ε hε.1 hε.2).2.trans (hB ε hε.1 hε.2).1
  rw [one_div,inv_mul_le_iff₀ hpm] at hlow
  have hd : 0 ≤ density (law f) s ε := div_nonneg measureReal_nonneg
    (mul_nonneg (by norm_num) hε.1.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cutoff ω ε from hnn),
    abs_of_nonneg hd,cutoff,← intervalIntegral.integral_add_adjacent_intervals
      (reciprocal_int h hρ.1 hρ.2.le hR') (reciprocal_int h hR hR' le_rfl)]
  linarith

namespace Twin

/-- In the divergent case the explicit terrain attains the lower order,
without a change in the argument of the inverse primitive. -/
theorem sharp_order (hdiv : osgood ω = ⊤) :
    density (law (terrain ω)) 0 =Θ[𝓝[>] 0] cutoff ω := by
  refine ⟨isBigO_iff.mpr ⟨2 * (136 / π),?_⟩,
    lower_order h hdiv (regular h) (interior_pass h)⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num),
    (h.osgood_tendsto hdiv one_pos le_rfl).eventually (eventually_ge_atTop 1)]
    with ε hε hc
  change 1 ≤ cutoff ω ε at hc
  have hd : 0 ≤ density (law (terrain ω)) 0 ε := div_nonneg measureReal_nonneg
    (mul_nonneg (by norm_num) hε.1.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd,abs_of_nonneg (zero_le_one.trans hc)]
  refine (equation_three h hε.1 hε.2).trans ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (show 1 + cutoff ω ε ≤ 2 * cutoff ω ε by linarith)
    (by positivity)

/-- Every path attaining the pass must visit the saddle. -/
theorem must_cross (γ : Path (peak ω : ℂ) (-(peak ω : ℂ)))
    (hg : range γ ⊆ high (terrain ω) 0) : (0:ℂ) ∈ range γ := by
  have hp := (peak_spec h).1.1
  obtain ⟨z,hz,hz0⟩ := (isPreconnected_range γ.continuous).intermediate_value
    (show -(peak ω : ℂ) ∈ range γ from ⟨1,γ.target⟩)
    (show (peak ω : ℂ) ∈ range γ from ⟨0,γ.source⟩)
    Complex.continuous_re.continuousOn
    (show (0:ℝ) ∈ Icc (-(peak ω : ℂ)).re (peak ω : ℂ).re from
      ⟨by simp [hp.le], by simp [hp.le]⟩)
  obtain ⟨hd,hf⟩ := hg hz
  rw [terrain,hz0,evenU_zero,show q 0 = 0 by norm_num [q]] at hf
  have hi := (coords hd).2
  have hz1 := (h.even_zero_iff hi).mp (le_antisymm (by linarith) (h.even_nonneg hi))
  have he : z = 0 := Complex.ext hz0 hz1
  exact he ▸ hz

end Twin

/-- The §4 proposition. There is a global C¹ witness with exactly three
critical points on the closed disc, an ordinary saddle, two strict summits,
a joining path at the pass, and matching lower and upper density orders. -/
theorem section_four (hdiv : osgood ω = ⊤) :
    ∃ (f : ℂ → ℝ) (P Q : ℂ),
      ContDiff ℝ 1 f ∧
      (∀ z ∈ disc, ∀ w ∈ disc, dist z w ≤ 1 → ‖∇ f z - ∇ f w‖ ≤ 24 * ω (dist z w)) ∧
      (∀ z ∈ disc, f z ≤ 1/16 ∧ (f z = 1/16 ↔ z = P ∨ z = Q)) ∧
      (∀ᶠ z in 𝓝[≠] P, f z < f P) ∧ (∀ᶠ z in 𝓝[≠] Q, f z < f Q) ∧
      (∀ z ∈ disc, ∇ f z = 0 ↔ z = 0 ∨ z = P ∨ z = Q) ∧
      f 0 = 0 ∧ OrdinarySaddle f 0 ∧ InteriorPass f P Q 0 ∧
      JoinedIn (high f 0) P Q ∧
      (∀ γ : Path P Q, range γ ⊆ high f 0 → (0:ℂ) ∈ range γ) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1/2 →
        density (law f) 0 ε ≤ (136 / π) * (1 + cutoff ω ε)) ∧
      density (law f) 0 =Θ[𝓝[>] 0] cutoff ω ∧
      Tendsto (density (law f) 0) (𝓝[>] 0) atTop := by
  exact ⟨Twin.terrain ω,Twin.peak ω,-(Twin.peak ω : ℂ),Twin.c1 h,
    fun _ hz _ _ hd => Twin.gradient_control h hz hd,fun _ hz => Twin.summit_values h hz,
    (Twin.strict_peaks h).1,(Twin.strict_peaks h).2,fun _ hz => Twin.critical_iff h hz,
    Twin.terrain_zero ω,Twin.saddle h,Twin.interior_pass h,Twin.bridge h,
    Twin.must_cross h,fun _ he he' => Twin.equation_three h he he',Twin.sharp_order h hdiv,
    infinite_density (Twin.regular h) h hdiv (Twin.interior_pass h)⟩

end MountainPasses
