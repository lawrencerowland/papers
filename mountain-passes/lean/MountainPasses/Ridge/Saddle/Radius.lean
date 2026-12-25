import MountainPasses.Ridge.Saddle.FiniteScale

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

def A (f : ℝ → ℝ) (h : ℝ) := (inverse f h)^2
def B (f : ℝ → ℝ) (h : ℝ) := 8*(2*h*J f (inverse f h)-A f h)

namespace FiniteScale
variable {f : ℝ → ℝ} (g : FiniteScale f) {r h : ℝ}
include g

theorem ratio_cont : ContinuousOn (fun x => x/f x) (Ioi 0) :=
  continuousOn_id.div g.cont (fun _ hx => (g.pos hx).ne')

theorem J_int (hr : 0 < r) :
    IntervalIntegrable (fun x => x/f x) volume 0 r := by
  refine g.finite.trans ?_
  apply ContinuousOn.intervalIntegrable
  exact g.ratio_cont.mono (fun t ht => lt_of_lt_of_le (lt_min one_pos hr) ht.1)

theorem J_deriv (hr : 0 < r) : HasDerivAt (J f) (r/f r) r :=
  intervalIntegral.integral_hasDerivAt_right (g.J_int hr)
    (g.ratio_cont.stronglyMeasurableAtFilter isOpen_Ioi _ hr)
    (g.ratio_cont.continuousAt (isOpen_Ioi.mem_nhds hr))

theorem J_smooth (hr : 0 < r) : ContDiffAt ℝ ∞ (J f) r := by
  have hc : ContDiffOn ℝ ∞ (J f) (Ioi 0) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (g.J_deriv hx).differentiableAt.differentiableWithinAt,?_⟩
    have hd : ContDiffOn ℝ ∞ (fun x => x/f x) (Ioi 0) :=
      fun x hx => (contDiffAt_id.div (g.smooth hx) (g.pos hx).ne').contDiffWithinAt
    exact hd.congr (fun x hx => (g.J_deriv hx).deriv)
  exact hc.contDiffAt (isOpen_Ioi.mem_nhds hr)

theorem J_lower (hr : 0 < r) : r^2 ≤ f r * J f r := by
  have ht := intervalIntegral.integral_mono_on_of_le_Ioo hr.le
    (intervalIntegrable_const (c := r/f r)) (g.J_int hr) (fun t ht =>
      (div_le_div_iff₀ (g.pos hr) (g.pos ht.1)).mpr (g.chord ht.1 ht.2.le))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,← mul_div_assoc,← sq] at ht
  simpa only [J,mul_comm] using (div_le_iff₀ (g.pos hr)).mp ht

theorem A_d (hh : 0 < h) :
    HasDerivAt (A f) (2*inverse f h/deriv f (inverse f h)) h := by
  simpa only [A,Nat.cast_ofNat,Nat.reduceSub,pow_one,div_eq_mul_inv,Pi.pow_def] using
    (g.inv_d hh).pow 2

theorem A_dd (hh : 0 < h) :
    deriv (deriv (A f)) h =
      (2-2*(inverse f h*deriv (deriv f) (inverse f h)/deriv f (inverse f h))) /
        (deriv f (inverse f h))^2 := by
  have he : deriv (A f) =ᶠ[𝓝 h] fun t => 2*inverse f t/deriv f (inverse f t) := by
    filter_upwards [lt_mem_nhds hh] with t ht
    exact (g.A_d ht).deriv
  have hp := (g.dpos (g.inv_pos hh)).ne'
  have hd := ((g.dsmooth (g.inv_pos hh)).differentiableAt (by simp)).hasDerivAt.comp h (g.inv_d hh)
  rw [he.deriv_eq]
  erw [(((g.inv_d hh).const_mul 2).fun_div hd hp).deriv]
  simp only [Function.comp_apply]
  field_simp

theorem A_power (hh : 0 < h) :
    A f h ≤ h*deriv (A f) h ∧ h*deriv (A f) h ≤ 2*A f h := by
  have hp := g.inv_pos hh
  have hd := g.dpos hp
  have hl := g.low hp
  have hu := g.high hp
  rw [g.right hh] at hl hu
  rw [(g.A_d hh).deriv,A]
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

theorem A_gauge : Gauge (A f) where
  smooth := fun {_} hh => (g.inv_smooth hh).pow 2
  pos := fun {_} hh => sq_pos_of_pos (g.inv_pos hh)
  low := fun {_} hh => (g.A_power hh).1
  high := fun {_} hh => (g.A_power hh).2
  second := by
    intro h hh
    have hp := g.inv_pos hh
    have hd := g.dpos hp
    have hl := g.low hp
    rw [g.right hh] at hl
    have he : |inverse f h * deriv (deriv f) (inverse f h) / deriv f (inverse f h)| ≤ 1 := by
      rw [abs_div,abs_mul,abs_of_pos hd,abs_of_pos hp,div_le_one hd]
      exact g.curvature hp
    have ht : |2 - 2*(inverse f h * deriv (deriv f) (inverse f h) /
        deriv f (inverse f h))| ≤ 4 := by
      rw [abs_le] at he ⊢
      constructor <;> linarith [he.1,he.2]
    rw [g.A_dd hh,abs_div,abs_of_pos (sq_pos_of_pos hd),← mul_div_assoc,
      div_le_iff₀ (sq_pos_of_pos hd),A]
    apply (mul_le_mul_of_nonneg_left ht (sq_nonneg h)).trans
    have hs := pow_le_pow_left₀ hh.le hl 2
    rw [mul_pow] at hs
    linarith [sq_nonneg h]

theorem B_lower (hh : 0 < h) : 8*A f h ≤ B f h := by
  have he := g.J_lower (g.inv_pos hh)
  rw [g.right hh] at he
  unfold B A
  linarith

theorem B_d (hh : 0 < h) : HasDerivAt (B f) (16 * J f (inverse f h)) h := by
  have hi := (g.J_deriv (g.inv_pos hh)).comp h (g.inv_d hh)
  have he := ((((hasDerivAt_id' h).const_mul 2).mul hi).sub (g.A_d hh)).const_mul 8
  rw [g.right hh] at he
  convert he using 1
  simp only [Function.comp_apply]
  have hd := g.dpos (g.inv_pos hh)
  field_simp
  ring

theorem B_power (hh : 0 < h) : h*deriv (B f) h = B f h + 8*A f h := by
  rw [(g.B_d hh).deriv,B]
  ring

theorem B_dd (hh : 0 < h) : h*deriv (deriv (B f)) h = 8*deriv (A f) h := by
  have he : deriv (B f) =ᶠ[𝓝 h] fun t => 16 * J f (inverse f t) := by
    filter_upwards [lt_mem_nhds hh] with t ht
    exact (g.B_d ht).deriv
  have hi := (g.J_deriv (g.inv_pos hh)).comp h (g.inv_d hh)
  rw [he.deriv_eq]
  erw [(hi.const_mul 16).deriv,(g.A_d hh).deriv,g.right hh]
  have hd := g.dpos (g.inv_pos hh)
  field_simp
  ring

theorem B_gauge : Gauge (B f) where
  smooth := by
    intro h hh
    have ha := g.A_gauge.smooth hh
    have hj := (g.J_smooth (g.inv_pos hh)).comp h (g.inv_smooth hh)
    exact contDiffAt_const.mul (((contDiffAt_const.mul contDiffAt_id).mul hj).sub ha)
  pos := fun {_} hh => (mul_pos (by norm_num : (0:ℝ) < 8)
    (g.A_gauge.pos hh)).trans_le (g.B_lower hh)
  low := by
    intro h hh
    rw [g.B_power hh]
    linarith [g.A_gauge.pos hh]
  high := by
    intro h hh
    rw [g.B_power hh]
    linarith [g.B_lower hh]
  second := by
    intro h hh
    have hd : 0 < deriv (deriv (B f)) h :=
      pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ)<8)
        (g.A_gauge.dpos hh)).trans_eq (g.B_dd hh).symm) hh.le
    rw [abs_of_pos hd,sq,mul_assoc,g.B_dd hh]
    linarith [g.A_gauge.high hh,g.B_lower hh,g.A_gauge.pos hh]

end FiniteScale
end MountainPasses.Ridge
