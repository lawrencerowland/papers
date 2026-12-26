import Water.Damping

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! With both gains equal to one the swing on the last rows
is just wider than the bump. The bonus shrinks like √y.
At u = 98 it vanishes, leaving the limiting swing unchanged. -/

def gain (u : ℝ) := S (99-u)
def bonus (u : ℝ) := S (98-u)
def wave (u y : ℝ) := (gain u * ((1+bonus u*√y)/2))*sin (phase y)
def centre (u y : ℝ) := S (2*y-1)+(1-S (128*y-1))*wave u y/8
def setting (u y : ℝ) := arcsin (wave u y)*y
def bank (u : ℝ) (p : Plane) := raw (setting u p.2) p

theorem gain_bound (u : ℝ) : 0 ≤ gain u ∧ gain u ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem bonus_bound (u : ℝ) : 0 ≤ bonus u ∧ bonus u ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem wave_bound (u : ℝ) (hy : y ≤ 1) : |wave u y| ≤ gain u := by
  have h := mul_le_one₀ (bonus_bound u).2 (sqrt_nonneg y) (sqrt_le_one.mpr hy)
  have hp := mul_nonneg (bonus_bound u).1 (sqrt_nonneg y)
  rw [wave,abs_mul,abs_mul,abs_of_nonneg (gain_bound u).1,
    abs_of_nonneg (show 0 ≤ (1+bonus u*√y)/2 by linarith)]
  apply le_trans (mul_le_of_le_one_right (by
    exact mul_nonneg (gain_bound u).1 (by linarith)) (abs_sin_le_one _))
  exact mul_le_of_le_one_right (gain_bound u).1 (by linarith)

theorem row (u y : ℝ) : east (setting u y) y = centre u y := by
  rcases le_total y 1 with hy|hy
  · have hv := abs_le.mp ((wave_bound u hy).trans (gain_bound u).2)
    have he : sin (setting u y*y⁻¹) = wave u y := by
      by_cases hn : y = 0
      · simp [hn,wave,phase]
      rw [setting,mul_inv_cancel_right₀ hn,sin_arcsin hv.1 hv.2]
    rw [east,he,centre]
  rw [east,centre,smoothTransition.one_of_one_le (by linarith : 1 ≤ 128*y-1),
    sub_self,zero_mul,zero_mul]

theorem centre_near (u : ℝ) (h : y ≤ 1/128) : centre u y = wave u y/8 := by
  rw [centre,smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (by linarith : 128*y-1 ≤ 0),sub_zero,one_mul,zero_add]

theorem centre_limit (u : ℝ) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (centre u) y := by
  unfold centre wave phase
  fun_prop (disch := first | exact hy | positivity)

theorem formula (u : ℝ) (p : Plane) :
    bank u p = taper p.1 * (foot p.2 * factor p.1 p.2 +
        extra p.2 * bump (p.1-centre u p.2)) := by
  rw [bank,raw,row]

theorem smoothed :
    ContDiff ℝ ∞ (fun p : Space => extra p.2 * bump (p.1.2-centre p.1.1 p.2)) := by
  let f : Atlas → ℝ := fun z =>
    bump (z.1.1.2-(S (2*z.1.2-1)+(1-S (128*z.1.2-1))*((gain z.1.1.1*((1+bonus z.1.1.1*z.2.1)/2))*z.2.2.1)/8))
  have hf : ContDiff ℝ ∞ f := by unfold f bump gain bonus;fun_prop
  let g := fun p : Space => bump (p.1.2-centre p.1.1 p.2)
  have hg (b : ℝ) (hb : 0 < b) : ContDiff ℝ ∞ (fun p : Space => S (b*p.2)*g p) := by
    simpa only [f,g,centre,wave,hands,state,div_one] using oscillate hf b hb
  have hh : ContDiff ℝ ∞ (fun p : Space => S (p.2/2)*g p) := by
    convert hg (1/2) (by norm_num) using 1
    ext p;rw [one_div,inv_mul_eq_div]
  have hi : ContDiff ℝ ∞ (fun p : Space => S p.2*g p) := by
    simpa only [one_mul] using hg 1 zero_lt_one
  have hj : ContDiff ℝ ∞ (fun p : Space => S (p.2-1)*g p) := by
    have h := (show ContDiff ℝ ∞ (fun p : Space => S (p.2-1)) by fun_prop).mul hi
    convert h using 1
    ext p
    rcases le_total p.2 1 with he|he
    · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr he),zero_mul,zero_mul]
    rw [smoothTransition.one_of_one_le he,one_mul]
  change ContDiff ℝ ∞ (fun p : Space => extra p.2*g p)
  convert (((contDiff_const (c := (400:ℝ))).mul hh).add
    ((contDiff_const (c := (300:ℝ))).mul (hg 4 (by norm_num))) |>.add
    ((contDiff_const (c := (100:ℝ))).mul hi) |>.sub
    ((contDiff_const (c := (800:ℝ))).mul hj)) using 1
  ext p;unfold extra;ring

theorem joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => bank p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Plane => ((p.1,p.2.1),p.2.2)) := by fun_prop
  have he := smoothed.comp h
  simp only [formula]
  apply ContDiff.mul
  · unfold taper;fun_prop
  apply ContDiff.add
  · apply ContDiff.mul
    · unfold foot;fun_prop
    unfold factor west;fun_prop
  exact he

theorem smooth (u : ℝ) : ContDiff ℝ ∞ (bank u) :=
  by
    have hf := joint.comp (show ContDiff ℝ ∞ (fun p : Plane => (u,p)) by fun_prop)
    exact hf

end Water.RootRidge
