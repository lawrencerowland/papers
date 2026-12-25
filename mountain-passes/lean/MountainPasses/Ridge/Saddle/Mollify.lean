import MountainPasses.Ridge.Area.Ordinary
import MountainPasses.Radial
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff Convolution
namespace MountainPasses.Ridge

def kernel : ContDiffBump (-1/2:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
def capped (w : ℝ → ℝ) (r : ℝ) := w (clip r)
def moll (w : ℝ → ℝ) (r : ℝ) :=
  ∫ t, kernel.normed volume t * capped w (r * exp (-t))

/-! Smooth the modulus on the logarithmic scale, after extending it
constantly past one. Only monotonicity and the chord bound are needed. -/

variable {w : ℝ → ℝ} (h : Modulus w) {a b r : ℝ}
include h

theorem cap_cont : Continuous (capped w) :=
  h.continuous.comp_continuous (show Continuous clip by unfold clip;fun_prop) clip_mem

theorem cap_mono : Monotone (capped w) :=
  fun _ _ hab => h.mono (clip_mem _) (clip_mem _) (min_le_min (max_le_max hab le_rfl) le_rfl)

theorem cap_zero : capped w 0 = 0 := by simp [capped,clip,h.zero]

omit h in
theorem cap_eq (ha : a ∈ Icc (0:ℝ) 1) : capped w a = w a := by
  simp only [capped,clip,max_eq_left ha.1,min_eq_left ha.2]

theorem cap_chord (ha : 0 ≤ a) (hab : a ≤ b) : a * capped w b ≤ b * capped w a := by
  by_cases hb : b ≤ 1
  · rw [cap_eq ⟨ha,hab.trans hb⟩,cap_eq ⟨ha.trans hab,hb⟩]
    exact h.chord ha hab hb
  have he : capped w b = 1 := by simp [capped,clip,min_eq_right (le_max_of_le_left
    (le_of_not_ge hb)), h.one]
  rw [he,mul_one]
  rcases le_total a 1 with h1|h1
  · rw [cap_eq ⟨ha,h1⟩]
    exact (h.id_le ⟨ha,h1⟩).trans
      (le_mul_of_one_le_left (ha.trans (h.id_le ⟨ha,h1⟩)) (by linarith))
  rw [capped,clip,min_eq_right (le_max_of_le_left h1),h.one,mul_one]
  exact hab

theorem moll_integrable (r : ℝ) :
    Integrable (fun t => kernel.normed volume t * capped w (r*exp (-t))) := by
  have hc : Continuous (fun t => capped w (r*exp (-t))) :=
    (cap_cont h).comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  exact (kernel.continuous_normed.mul hc).integrable_of_hasCompactSupport
    (kernel.hasCompactSupport_normed.mul_right (f' := fun t => capped w (r*exp (-t))))

theorem moll_compare (r : ℝ) :
    capped w r ≤ moll w r ∧ moll w r ≤ exp 1 * capped w r := by
  have hb (t) (ht : kernel.normed volume t ≠ 0) : 1 ≤ exp (-t) ∧ exp (-t) ≤ exp 1 := by
    have hh : t ∈ Function.support (kernel.normed volume) := ht
    rw [kernel.support_normed_eq,mem_ball, Real.dist_eq] at hh
    change |t - -1/2| < 1/2 at hh
    obtain ⟨hl,hu⟩ := abs_lt.mp hh
    exact ⟨Real.one_le_exp_iff.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
  have hh (t) (ht : kernel.normed volume t ≠ 0) :
      capped w r ≤ capped w (r*exp (-t)) ∧ capped w (r*exp (-t)) ≤ exp 1 * capped w r := by
    rcases le_or_gt r 0 with hr|hr
    · have hz : r * exp (-t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr (exp_pos _).le
      simp [capped,clip,max_eq_right hr,max_eq_right hz,h.zero]
    have he := le_mul_of_one_le_right hr.le (hb t ht).1
    refine ⟨cap_mono h he,?_⟩
    apply le_of_mul_le_mul_left _ hr
    exact (cap_chord h hr.le he).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb t ht).2 hr.le)
        ((cap_zero h).symm.trans_le (cap_mono h hr.le)))
  have hc (d : ℝ) : (∫ t, kernel.normed volume t * d) = d := by
    rw [integral_mul_const,kernel.integral_normed,one_mul]
  constructor
  · refine (hc _).symm.trans_le (integral_mono (kernel.integrable_normed.mul_const _)
      (moll_integrable h r) ?_)
    intro t
    by_cases ht : kernel.normed volume t = 0
    · simp [ht]
    exact mul_le_mul_of_nonneg_left (hh t ht).1 (kernel.nonneg_normed t)
  · refine (integral_mono (moll_integrable h r) (kernel.integrable_normed.mul_const _)
      ?_).trans_eq (hc _)
    intro t
    by_cases ht : kernel.normed volume t = 0
    · simp [ht]
    exact mul_le_mul_of_nonneg_left (hh t ht).2 (kernel.nonneg_normed t)

theorem moll_mono : Monotone (moll w) := by
  intro a b hab
  apply integral_mono (moll_integrable h a) (moll_integrable h b)
  exact fun t => mul_le_mul_of_nonneg_left (cap_mono h
    (mul_le_mul_of_nonneg_right hab (exp_pos (-t)).le)) (kernel.nonneg_normed t)

theorem moll_chord (ha : 0 ≤ a) (hab : a ≤ b) : a*moll w b ≤ b*moll w a := by
  unfold moll
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono ((moll_integrable h b).const_mul a) ((moll_integrable h a).const_mul b)
  intro t
  have ht := exp_pos (-t)
  have he := cap_chord h (mul_nonneg ha ht.le) (mul_le_mul_of_nonneg_right hab ht.le)
  dsimp only
  rw [mul_left_comm a,mul_left_comm b]
  apply mul_le_mul_of_nonneg_left _ (kernel.nonneg_normed t)
  apply le_of_mul_le_mul_left _ ht
  convert he using 1 <;> ring

theorem moll_smooth (hr : 0 < r) : ContDiffAt ℝ ∞ (moll w) r := by
  let g : ℝ → ℝ := fun t => capped w (exp t)
  have hg : Continuous g := (cap_cont h).comp continuous_exp
  have hc := HasCompactSupport.contDiff_convolution_left (n := ⊤)
    (ContinuousLinearMap.mul ℝ ℝ) (kernel.hasCompactSupport_normed (μ := volume))
    kernel.contDiff_normed (hg.locallyIntegrable (μ := volume))
  apply (hc.contDiffAt.comp r (contDiffAt_id.log hr.ne')).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs
  change 0 < s at hs
  simp only [Function.comp_apply,id_eq,convolution_mul,g,sub_eq_add_neg,Real.exp_add,
    Real.exp_log hs,moll]

theorem moll_zero : moll w 0 = 0 := by
  have hh := moll_compare h 0
  rw [cap_zero h,mul_zero] at hh
  exact le_antisymm hh.2 hh.1

theorem moll_cont : Continuous (moll w) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases lt_trichotomy r 0 with hr|rfl|hr
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [gt_mem_nhds hr] with s hs
    have hc := moll_compare h s
    have hh : capped w s = 0 := by simp [capped,clip,max_eq_right (le_of_lt hs),h.zero]
    rw [hh,mul_zero] at hc
    exact le_antisymm hc.1 hc.2
  · unfold ContinuousAt
    rw [moll_zero h]
    have hl := (cap_cont h).continuousAt (x := 0)
    have hu := (continuousAt_const (y := exp 1)).mul hl
    unfold ContinuousAt at hl hu
    simp only [cap_zero h,mul_zero] at hl hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun s => (moll_compare h s).1) (fun s => (moll_compare h s).2)
  exact (moll_smooth h hr).continuousAt

theorem moll_pos (hr : 0 < r) : 0 < moll w r := by
  have he : 0 < clip r := lt_min (lt_max_of_lt_left hr) zero_lt_one
  exact (h.pos he (clip_mem r).2).trans_le (moll_compare h r).1

theorem moll_d (hr : 0 < r) : r * deriv (moll w) r ≤ moll w r := by
  have ht : AntitoneOn (fun t => moll w t / t) (Ioi 0) := by
    intro x hx y hy hxy
    rw [div_le_div_iff₀ (show 0 < y from hy) (show 0 < x from hx)]
    simpa only [mul_comm] using moll_chord h (le_of_lt hx) hxy
  have hd := ht.derivWithin_nonpos (x := r)
  erw [derivWithin_of_isOpen isOpen_Ioi hr,
    (((moll_smooth h hr).differentiableAt (by simp)).hasDerivAt.div
      (hasDerivAt_id' r) hr.ne').deriv] at hd
  have hh := (div_le_iff₀ (sq_pos_of_pos hr)).mp hd
  linarith

end MountainPasses.Ridge
