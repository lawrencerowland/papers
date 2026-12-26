import Detours.BankShape

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

local notation "E" => expNegInvGlue

def divided (y : ℝ) := (1-S (64*y-1))*(400 * (E (4*y))^7 / denom (y/2) +
   100 * (E (4*y))^3 / denom y)

theorem div_smooth : ContDiff ℝ ∞ divided := by
  have hz (r : ℝ) : denom r ≠ 0 := (smoothTransition.pos_denom r).ne'
  have hd : ContDiff ℝ ∞ denom := by unfold denom;fun_prop
  unfold divided
  fun_prop (disch := intro r;exact hz _)

theorem div_eq (y : ℝ) : baseHeight y = E (4*y) * divided y := by
  have h₁ : E (y/2) = (E (4*y))^8 := by
    convert power_glue (4*y) 8 (by norm_num) using 2
    push_cast;ring
  have h₂ : E y = (E (4*y))^4 := by
    convert power_glue (4*y) 4 (by norm_num) using 2
    push_cast;ring
  have eq (r : ℝ) : S r = E r / denom r := rfl
  rw [baseHeight,divided,eq (y/2),eq y,h₁,h₂]
  ring

def mode (L : ℝ → ℝ) (x y u : ℝ) :=
  divided y * broad (displace y u) x + (gain y - divided y) *
    narrow (width y (displace y u)) (top L y (displace y u)) x

theorem put_back (L : ℝ → ℝ) (x y u : ℝ) :
    profile L y (displace y u) x = E (4*y) * mode L x y u := by
  rw [profile,rest,div_eq,extract,mode];ring

def oscillation (L : ℝ → ℝ) (z : Jet) :=
  mask z.2.1 * (mode L z.1.1 (z.1.2/4) z.2.2.1 - mode L z.1.1 (z.1.2/4) 0)

theorem osc_smooth {L : ℝ → ℝ} (hL : Slider L) :
    ContDiff ℝ ∞ (oscillation L) := by
  have hd := div_smooth
  have hg := gain_smooth
  have hl := hL.smooth
  unfold oscillation mode mask narrow width top broad displace
  fun_prop

theorem osc_zero (L : ℝ → ℝ) : Waves.quiet (oscillation L) := by
  intro z hz;rw [oscillation,mask_out hz,zero_mul]

theorem osc_read (L : ℝ → ℝ) (N : Plan) (x y : ℝ) :
    oscillation L (lift (frequency N) (x,4*y)) =
    mode L x y (sin (angle (frequency N) (4*y))) - mode L x y 0 := by
  simp only [oscillation,lift,mul_div_cancel_left₀ y (by norm_num : (4:ℝ) ≠ 0)]
  rcases mask_law (offset (4*y)) with h|h
  · rw [h,one_mul]
  simp [angle,h]

theorem smooth_plain {N : Plan} {L : ℝ → ℝ} (hn : Slow (frequency N)) (hL : Slider L) :
    ContDiff ℝ ∞ (plain N L) := by
  let r (p : Plane) := (p.1,4*p.2)
  have hr : ContDiff ℝ ∞ r := by unfold r;fun_prop
  have hh : ContDiff ℝ ∞ (fun p : Plane => E (4*p.2) * mode L p.1 p.2 0) := by
    have hd := div_smooth
    have hg := gain_smooth
    have hl := hL.smooth
    unfold mode narrow width top broad displace;fun_prop
  have ht : ContDiff ℝ ∞ (fun p : Plane => taper p.1) := by unfold taper;fun_prop
  have hf : ContDiff ℝ ∞ (fun p : Plane => foot p.2 * factor p.1 p.2) := by
    unfold foot factor west;fun_prop
  have h := ht.mul (hf.add (hh.add ((damped hn (osc_smooth hL) (osc_zero L)).comp hr)))
  convert h using 1
  ext p
  simp only [Function.comp_apply, r, smul_eq_mul, osc_read, plain, swing, put_back]
  ring

theorem swing_cont (N : Plan) {y : ℝ} (hy : 0 < y) : ContinuousAt (swing N) y := by
  have hv : ContinuousAt (fun y : ℝ => angle (frequency N) (4*y)) y :=
    (angle_cont _ (show 0 < 4*y by positivity)).comp (f := fun t : ℝ => 4*t) (by fun_prop)
  unfold swing displace;fun_prop (disch := assumption)

end Bank
end Detours
