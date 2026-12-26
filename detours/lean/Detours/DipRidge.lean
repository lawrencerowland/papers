import Detours.DescentRate
import Detours.Ends

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

/- The crest swings just less than the radius of its support.
   At every row the straight middle stays dry at exactly 400. -/
def amplitude : ℝ := 251/4096
def sway (a : ℕ → ℝ) (y : ℝ) :=
  y * arcsin (8*amplitude * sin (angle a (4*y)))

theorem sway_read (a : ℕ → ℝ) (y : ℝ) :
    centre (sway a) y = S (2*y-1) +
      (1-S (128*y-1)) * (amplitude * sin (angle a (4*y))) := by
  by_cases h : y = 0
  · subst y
    norm_num [centre,east,sway,angle,offset,cell,curve,smoothTransition.zero_of_nonpos]
  have ha : |8*amplitude * sin (angle a (4*y))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (by norm_num [amplitude])
  rw [centre,east,sway,mul_comm y,mul_inv_cancel_right₀ h,
    sin_arcsin (abs_le.mp ha).1 (abs_le.mp ha).2]
  ring

def faint (z : Jet) := mask z.2.1 * changed z.1.1 (z.1.2/4) (8*amplitude*z.2.2.1)

theorem faint_part (a : ℕ → ℝ) (x y : ℝ) :
    faint (lift a (x,4*y)) =
      bump (x-centre (sway a) y) - bump (x - east 0 y) := by
  have hz : east 0 y = S (2*y-1) := by simp [east]
  simp only [faint,lift,sway_read,hz,mul_div_cancel_left₀ y (by norm_num : (4:ℝ) ≠ 0)]
  rcases mask_law (offset (4*y)) with h|h
  · rw [h,one_mul,changed]
    ring_nf
  simp [angle,h,changed]

theorem works_sway {a : ℕ → ℝ} (ha : Slow a) : Works (sway a) := by
  refine ⟨?_,?_⟩
  · let r (p : Plane) := (p.1,4*p.2)
    have hr : ContDiff ℝ ∞ r := by unfold r;fun_prop
    have hg : ContDiff ℝ ∞ (fun p : Plane => taper p.1 * gain p.2) :=
      (show ContDiff ℝ ∞ (fun p : Plane => taper p.1) by unfold taper;fun_prop).mul
        (gain_smooth.comp contDiff_snd)
    have hh : ContDiff ℝ ∞ faint := by unfold faint mask changed bump;fun_prop
    have ho : Waves.quiet faint := by intro z hz;rw [faint,mask_out hz,zero_mul]
    have hs := (Last.smooth 0).add (hg.mul ((damped ha hh ho).comp hr))
    convert hs using 1
    ext p
    simp only [Function.comp_apply,r,smul_eq_mul,faint_part,centre,base,raw,extract]
    ring
  intro y hy
  have hv : ContinuousAt (fun y : ℝ => angle a (4*y)) y :=
    (angle_cont a (show 0 < 4*y by positivity)).comp (f := fun t : ℝ => 4*t) (by fun_prop)
  rw [show centre (sway a) = _ from funext (sway_read a)]
  fun_prop (disch := assumption)

theorem limit_swing (a : ℕ → ℝ) {y : ℝ} (hy : y ≤ 1/64) :
    |centre (sway a) y| ≤ amplitude := by
  rw [sway_read,smoothTransition.zero_of_nonpos (by linarith : 2*y-1 ≤ 0),
    zero_add,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ amplitude by norm_num [amplitude]),
    abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
  exact (mul_le_of_le_one_left (mul_nonneg (by norm_num [amplitude]) (abs_nonneg _))
    (sub_le_self _ (smoothTransition.nonneg _))).trans
      (mul_le_of_le_one_right (by norm_num [amplitude]) (abs_sin_le_one _))

theorem extreme {N : ℕ → ℕ} {n i : ℕ} (hn : 32 ≤ n) (hm : 1 ≤ N n) (hi : i ≤ N n) :
    centre (sway (frequency N)) (row n (N n) i) = (-1:ℝ)^i * amplitude := by
  have hy := (row_bounds hn hm hi).1
  have h := peg hn hm hi
  rw [east_dial _ hy.1.ne',
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : 2*row n (N n) i-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : 128*row n (N n) i-1 ≤ 0),
    zero_add,sub_zero,one_mul,div_left_inj' (by norm_num : (8:ℝ) ≠ 0)] at h
  rw [sway_read,
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : 2*row n (N n) i-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : 128*row n (N n) i-1 ≤ 0),h]
  ring

end Descent
end Detours
