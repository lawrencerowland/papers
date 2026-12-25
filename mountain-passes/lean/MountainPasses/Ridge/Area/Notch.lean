import MountainPasses.Ridge.Area.Transport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

def mean (f : ℝ → ℝ) := ∫ t in (-(1/2):ℝ)..(1/2), f t

def notch (a y : ℝ) := smoothTransition ((1/2+y)/a) *
    smoothTransition ((1/2-y)/a) * smoothTransition ((y/a)^2)

def strip (a y : ℝ) := notch a y / mean (notch a)

variable {a c m : ℝ}

theorem mean_const (c : ℝ) : mean (fun _ => c) = c := by
  norm_num [mean,intervalIntegral.integral_const,smul_eq_mul]

theorem mean_affine {f : ℝ → ℝ} (hc : Continuous f) (b d : ℝ) :
    mean (fun y => b+d*f y) = b+d*mean f := by
  unfold mean
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_const.mul hc).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  exact congrArg (· + _) (mean_const b)

theorem notch_range (a y : ℝ) : notch a y ∈ Icc (0:ℝ) 1 := by
  have mul {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
      u*v ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩
  have h (x : ℝ) : smoothTransition x ∈ Icc (0:ℝ) 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  exact mul (mul (h _) (h _)) (h _)

theorem notch_even (a : ℝ) : Function.Even (notch a) := by
  intro y
  simp only [notch, sub_neg_eq_add, ← sub_eq_add_neg,neg_div,neg_sq]
  ring

theorem notch_smooth (ha : 0 < a) (y : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry notch) (a,y) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold Function.uncurry notch
  fun_prop (disch := exact ha.ne')

theorem notch_off (ha : 0 < a) {y : ℝ} (hy : 1/2 ≤ |y|) : notch a y = 0 := by
  unfold notch
  rcases le_abs.mp hy with h|h
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) ha.le),mul_zero,zero_mul]
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (show 1/2+y ≤ 0 by linarith) ha.le),zero_mul,zero_mul]

theorem notch_integral (ha : 0 < a) (ha' : a ≤ 1/8) : 1-4*a ≤ mean (notch a) := by
  have hc : Continuous (notch a) := by
    have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    exact (show ContDiff ℝ ∞ (notch a) by unfold notch; fun_prop).continuous
  have h1 : (∫ t in a..1/2-a, notch a t) = 1/2-a-a := by
    have he : EqOn (notch a) (fun _ => 1) (uIcc a (1/2-a)) := by
      rw [uIcc_of_le (by linarith : a ≤ 1/2-a)]
      intro y hy
      obtain ⟨h1,h2⟩ := hy
      have hh := (one_le_div ha).mpr h1
      simp only [notch,one_mul,smoothTransition.one_of_one_le ((one_le_div ha).mpr
          (by linarith : a ≤ 1/2+y)), smoothTransition.one_of_one_le
          ((one_le_div ha).mpr (by linarith : a ≤ 1/2-y)),
          smoothTransition.one_of_one_le (show 1 ≤ (y/a)^2 by nlinarith)]
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have h2 := intervalIntegral.integral_mono_interval (μ := volume) (f := notch a) (show 0 ≤ a from ha.le)
    (show a ≤ 1/2-a by linarith) (show 1/2-a ≤ 1/2 by linarith)
    (Filter.Eventually.of_forall (fun y => (notch_range a y).1)) (hc.intervalIntegrable _ _)
  have h3 := intervalIntegral.integral_comp_neg (notch a) (a := 0) (b := 1/2)
  simp_rw [notch_even a _,neg_zero] at h3
  unfold mean
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable 0 _)]
  linarith

theorem notch_mass (ha : 0 < a) (ha' : a ≤ 1/8) : 0 < mean (notch a) := by
  linarith [notch_integral ha ha']

theorem strip_mean (ha : 0 < a) (ha' : a ≤ 1/8) : mean (strip a) = 1 := by
  simp only [mean, strip, intervalIntegral.integral_div]
  exact div_self (notch_mass ha ha').ne'

theorem strip_smooth (ha : 0 < a) (ha' : a ≤ 1/8) (y : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry strip) (a,y) :=
  (notch_smooth ha y).div ((smooth_interval (f := Function.uncurry notch) isOpen_Ioi
      (fun _ h t => notch_smooth h t) (-(1/2)) (1/2) ha).comp (a,y) contDiffAt_fst)
    (notch_mass ha ha').ne'

theorem strip_cont (ha : 0 < a) (ha' : a ≤ 1/8) : Continuous (strip a) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((strip_smooth ha ha' t).comp t (contDiffAt_const.prodMk contDiffAt_id)).continuousAt

theorem strip_pos (ha : 0 < a) (ha' : a ≤ 1/8)
    (hc : 0 < c) (hm : 4*a*c < m) (y : ℝ) :
    0 < c + (m-c)*strip a y := by
  have hl := notch_integral ha ha'
  have hu := notch_mass ha ha'
  obtain ⟨hb,hd⟩ := notch_range a y
  unfold strip
  rw [← mul_div_assoc, add_div' _ _ _ hu.ne']
  apply div_pos _ hu
  rcases le_total c m with h|h
  · nlinarith [mul_pos hc hu,mul_nonneg (sub_nonneg.mpr h) hb]
  nlinarith [mul_le_mul_of_nonneg_left hl hc.le,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h)]

end MountainPasses.Ridge
