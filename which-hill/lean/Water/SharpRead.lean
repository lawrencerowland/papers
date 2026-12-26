import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.FlatRead

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! On the remaining settings a later sine coordinate cannot be
injective. Its absolute derivative would give an image too long
for the interval [-2,2]. -/

theorem reserve {D F H : Set ℝ} (hp : scarce D 0.03602)
    (hq : scarce F 0.06002) (hr : scarce H 0.00202) :
    MeasurableSet (zone \ (D ∪ F ∪ H)) ∧
      0.001 ≤ volume.real (zone \ (D ∪ F ∪ H)) := by
  have he := (hp.2.1.union hq.2.1).union hr.2.1
  have hs : D ∪ F ∪ H ⊆ zone := union_subset (union_subset hp.1 hq.1) hr.1
  have hf : volume zone ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  refine ⟨measurableSet_Icc.diff he,?_⟩
  rw [measureReal_diff hs he hf,zone,volume_real_Icc,max_eq_left (by norm_num)]
  linarith [hp.2.2,hq.2.2,hr.2.2,measureReal_union_le (μ:=volume) D F,
    measureReal_union_le (μ:=volume) (D ∪ F) H]

theorem gain_cd : ContDiff ℝ ∞ Thread.gain :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

def steep (k u : ℝ) := 2 * deriv Thread.gain u * sin (k*u) +
  2*Thread.gain u*(cos (k*u)*k)

theorem wave_deriv (k u : ℝ) : HasDerivAt (Track.wave k) (steep k u) u := by
  have hh := ((gain_cd.differentiable (by simp)) u).hasDerivAt
  have ht := (hh.const_mul 2).mul ((hasDerivAt_id' u).const_mul k).sin
  simpa only [steep,mul_one] using ht

theorem strong : ∃ M ≥ (1000000:ℝ), ∀ k ≥ M, ∀ u ∈ zone, 0.02 < |cos (k*u)| →
    10000 ≤ |steep k u| := by
  have hd : Continuous (fun u => |deriv Thread.gain u|) :=
    (gain_cd.continuous_deriv (by simp)).abs
  obtain ⟨v,hv,hh⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (99.9:ℝ) ≤ 100)) hd.continuousOn
  refine ⟨1000000+1000*|deriv Thread.gain v|,by linarith [abs_nonneg (deriv Thread.gain v)],?_⟩
  intro k hk u hu hc
  have hm : |deriv Thread.gain u| ≤ |deriv Thread.gain v| := hh hu
  have hp : 1000000 ≤ k := by linarith [abs_nonneg (deriv Thread.gain v)]
  have hpos : 0 < k := by linarith
  have ht : |2*deriv Thread.gain u*sin (k*u)| ≤ k/100 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_of_le_one_right (show 0 ≤ 2 * |deriv Thread.gain u| by positivity)
      (abs_sin_le_one (k*u)),abs_nonneg (deriv Thread.gain v)]
  have hg := deep hu
  have hb : k/50 ≤ |2*Thread.gain u*(cos (k*u)*k)| := by
    rw [abs_mul,abs_mul (cos (k*u)) k,abs_of_pos hpos,abs_of_pos (by linarith : 0 < 2*Thread.gain u)]
    have hs : 0.02 ≤ 2*Thread.gain u*|cos (k*u)| := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs hpos.le]
  have hy := abs_sub_abs_le_abs_sub (2*Thread.gain u*(cos (k*u)*k))
    (-(2*deriv Thread.gain u*sin (k*u)))
  rw [abs_neg,sub_neg_eq_add,add_comm (2*Thread.gain u*(cos (k*u)*k))] at hy
  unfold steep
  linarith

theorem short_image {S₀ : Set ℝ} (hz : S₀ ⊆ zone) (hm : MeasurableSet S₀)
    (hs : 0.001 ≤ volume.real S₀) (hd : ∀ u ∈ S₀, 10000 ≤ |steep k u|) :
    ¬ InjOn (Track.wave k) S₀ := by
  intro hi
  have he := integral_image_eq_integral_abs_deriv_smul hm (f':=steep k)
    (fun u _ => (wave_deriv k u).hasDerivWithinAt) hi (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  have ht : Continuous (fun u => |steep k u|) := by
    have hc := gain_cd.continuous_deriv (by simp)
    have hg := gain_cd.continuous
    unfold steep
    fun_prop
  have hf : volume S₀ ≠ ⊤ := (measure_mono hz).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have hl := setIntegral_ge_of_const_le hm hf hd (ht.continuousOn.integrableOn_compact
    (show IsCompact zone from isCompact_Icc) |>.mono_set hz)
  have hb : Track.wave k '' S₀ ⊆ Icc (-2:ℝ) 2 := by
    rintro _ ⟨u,_,rfl⟩
    exact abs_le.mp (by linarith [wave_est k u,(Thread.gain_bound u).2] :
      |Track.wave k u| ≤ 2)
  have hu := measureReal_mono (μ:=volume) hb isCompact_Icc.measure_lt_top.ne
  rw [volume_real_Icc,max_eq_left (by norm_num),he] at hu
  linarith

end Survey
end Water.Track
