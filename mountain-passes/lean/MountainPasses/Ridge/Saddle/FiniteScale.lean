import MountainPasses.Ridge.Saddle.Mollify
import MountainPasses.Ridge.Saddle.Gauge

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

def U (w : ℝ → ℝ) := primitive (moll w)
def J (f : ℝ → ℝ) (r : ℝ) := ∫ x in (0:ℝ)..r, x/f x

structure FiniteScale (f : ℝ → ℝ) : Prop extends Gauge f where
  curvature : ∀ {x}, 0 < x → x * |deriv (deriv f) x| ≤ deriv f x
  finite : IntervalIntegrable (fun r => r/f r) volume 0 1

variable {w : ℝ → ℝ} (h : Modulus w) {r : ℝ}
include h

theorem U_bounds (hr : 0 < r) : r*moll w r/2 ≤ U w r ∧ U w r ≤ r*moll w r := by
  have hc := moll_cont h
  have ht : (∫ t in (0:ℝ)..r, t * moll w r) ≤ (∫ t in (0:ℝ)..r, r * moll w t) := by
    apply intervalIntegral.integral_mono_on hr.le
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    exact fun t htr => moll_chord h htr.1 htr.2
  rw [intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const_mul] at ht
  constructor
  · apply le_of_mul_le_mul_left _ hr
    unfold U primitive
    linarith
  have hg := intervalIntegral.integral_mono_on (μ := volume) hr.le (hc.intervalIntegrable _ _)
    (intervalIntegrable_const (c := moll w r)) (fun t ht => moll_mono h ht.2)
  simpa only [U,primitive,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hg

theorem U_deriv (r : ℝ) : HasDerivAt (U w) (moll w r) r :=
  intervalIntegral.integral_hasDerivAt_right ((moll_cont h).intervalIntegrable _ _)
    ((moll_cont h).stronglyMeasurableAtFilter _ _) (moll_cont h).continuousAt

theorem U_d : deriv (U w) = moll w := funext fun x => (U_deriv h x).deriv

theorem U_gauge : Gauge (U w) where
  smooth := by
    have hc : ContDiffOn ℝ ∞ (U w) (Ioi 0) := by
      rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi,U_d h]
      exact ⟨fun t _ => (U_deriv h t).differentiableAt.differentiableWithinAt,
        fun t ht => (moll_smooth h ht).contDiffWithinAt⟩
    exact fun {r} hr => hc.contDiffAt (isOpen_Ioi.mem_nhds hr)
  pos := fun {r} hr => (half_pos (mul_pos hr (moll_pos h hr))).trans_le (U_bounds h hr).1
  low := by intro r hr;rw [U_d h];exact (U_bounds h hr).2
  high := by intro r hr;rw [U_d h];linarith [(U_bounds h hr).1]
  second := by
    intro r hr
    rw [U_d h,abs_of_nonneg (moll_mono h).deriv_nonneg]
    have ht := mul_le_mul_of_nonneg_left (moll_d h hr) hr.le
    linarith [(U_bounds h hr).1,mul_pos hr (moll_pos h hr)]

theorem U_size (hr : 0 < r) :
    r*capped w r / 2 ≤ U w r ∧ U w r ≤ exp 1*r*capped w r := by
  obtain ⟨ha,hb⟩ := U_bounds h hr
  obtain ⟨hx,hy⟩ := moll_compare h r
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx hr.le]
  linarith [mul_le_mul_of_nonneg_left hy hr.le]

theorem U_finite (hos : osgood w ≠ ⊤) : FiniteScale (U w) := by
  refine ⟨U_gauge h,?_,?_⟩
  · intro x hx
    rw [U_d h,abs_of_nonneg (moll_mono h).deriv_nonneg]
    exact moll_d h hx
  let I := Ioo (0:ℝ) 1
  have hp : ∀ x ∈ I, 0 < w x := fun _ hx => h.pos hx.1 hx.2.le
  have he : ∀ᵐ x ∂volume.restrict I, x ∈ I := ae_restrict_mem measurableSet_Ioo
  have hint : Integrable (fun x => 1/w x) (volume.restrict I) := by
    have hc : ContinuousOn (fun x => 1/w x) I := continuousOn_const.div
      (h.continuous.mono Ioo_subset_Icc_self) (fun x hx => (hp x hx).ne')
    exact ⟨hc.aestronglyMeasurable measurableSet_Ioo,
      (hasFiniteIntegral_iff_ofReal (he.mono fun x hx => (one_div_pos.mpr (hp x hx)).le)).mpr
        (lt_top_iff_ne_top.mpr hos)⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hg := U_gauge h
  have hc : ContinuousOn (fun x => x/U w x) I :=
    continuousOn_id.div (hg.cont.mono Ioo_subset_Ioi_self)
      (fun _ hx => (hg.pos hx.1).ne')
  apply (hint.const_mul 2).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [he] with x hx
  have hpos := hg.pos hx.1
  have hl := (U_size h hx.1).1
  rw [cap_eq ⟨hx.1.le,hx.2.le⟩] at hl
  rw [Real.norm_eq_abs,abs_of_pos (div_pos hx.1 hpos),← mul_div_assoc,
    div_le_div_iff₀ hpos (hp _ hx)]
  linarith

end MountainPasses.Ridge
