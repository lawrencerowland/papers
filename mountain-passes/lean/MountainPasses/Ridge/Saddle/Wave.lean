import MountainPasses.Ridge.Saddle.Invert
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

def turn (d : ℝ) := arccos d * 18 / π
def wave (f : ℝ → ℝ) (v s : ℝ) :=
  if v < 9 then Y f v s else if 9 < v then -Y f (18-v) s else 0
def level (f : ℝ → ℝ) (d s : ℝ) := wave f (turn d) s
def quad (z : ℂ) := z.re^2 - z.im^2
def direction (z : ℂ) := quad z / ‖z‖^2
def S (f : ℝ → ℝ) (z : ℂ) := if z = 0 then 0 else level f (direction z) (‖z‖^2)

variable {d s : ℝ}

theorem turn_cont : Continuous turn :=
  (continuous_arccos.mul continuous_const).div_const _

theorem turn_pos : turn d < 9 ↔ 0 < d := by
  rw [turn,div_lt_iff₀ pi_pos, ← arccos_lt_pi_div_two]
  constructor <;> intro hh <;> linarith

theorem turn_neg (d : ℝ) : turn (-d) = 18 - turn d := by
  unfold turn
  rw [arccos_neg]
  field_simp

@[simp] theorem turn_zero : turn 0 = 9 := by
  rw [turn,arccos_zero]
  field_simp
  ring

@[simp] theorem turn_one : turn 1 = 0 := by simp [turn]

theorem turn_range (d : ℝ) : turn d ∈ Icc (0:ℝ) 18 := by
  unfold turn
  exact ⟨div_nonneg (mul_nonneg (arccos_nonneg _) (by norm_num)) pi_pos.le,
    (div_le_iff₀ pi_pos).mpr (by linarith [arccos_le_pi d])⟩

theorem wave_neg (f : ℝ → ℝ) (v s : ℝ) : wave f (18-v) s = -wave f v s := by
  unfold wave
  rw [sub_sub_cancel]
  split_ifs <;> first | ring1 | linarith

theorem level_neg (f : ℝ → ℝ) (d s : ℝ) : level f (-d) s = -level f d s :=
  by rw [level,turn_neg,wave_neg,level]

theorem level_pos_side (hd : 0 < d) : level f d s = Y f (turn d) s :=
  if_pos (turn_pos.mpr hd)

@[simp] theorem level_zero (f : ℝ → ℝ) (s : ℝ) : level f 0 s = 0 := by
  simp [level,wave]

theorem level_axis (ht : turn d ≤ 1/4) : level f d s = inverse (B f) s := by
  have he : (fun x => Q f x (turn d)) = B f := funext fun _ => at_axis ht
  rw [level,wave,if_pos (by linarith : turn d < 9),Y,he]

theorem quad_sm : ContDiff ℝ ∞ quad :=
  (Complex.reCLM.contDiff.pow 2).sub (Complex.imCLM.contDiff.pow 2)

theorem direction_sm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ direction z :=
  quad_sm.contDiffAt.div (contDiffAt_id.norm_sq (𝕜 := ℝ)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

theorem direction_smul {r : ℝ} (hr : r ≠ 0) (z : ℂ) : direction (r • z) = direction z := by
  rw [direction,direction,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [quad,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,mul_pow,← mul_sub]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hr)]

theorem direction_point {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    direction (point 0 r t) = cos (2*t) := by
  have hn : ‖point 0 r t‖^2 = r^2 := by
    rw [point_polar,zero_add,Complex.norm_polarCoord_symm,sq_abs]
  rw [direction,hn,quad,point_polar,zero_add,Complex.polarCoord_symm_apply,
    Real.cos_two_mul']
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,
    add_zero,zero_add,mul_pow,← mul_sub]
  field_simp

variable (g : FiniteScale f)
include g

theorem wave_flank (hs : 0 < s) (hl : 31/32 ≤ v) (hu : v ≤ 18-31/32) :
    wave f v s = f (√s)*((9-v)/8) := by
  unfold wave
  split_ifs with h1 h2
  · exact Y_flank g h1 hs hl
  · rw [Y_flank g (by linarith : 18-v < 9) hs (by linarith : 31/32 ≤ 18-v)]
    ring
  have he : v = 9 := by linarith
  rw [he,sub_self,zero_div,mul_zero]

theorem level_flank (hs : 0 < s) (hl : 31/32 ≤ turn d) (hu : turn d ≤ 18-31/32) :
    level f d s = f (√s) * (18/π/8 * arcsin d) := by
  rw [level,wave_flank g hs hl hu]
  unfold turn arccos
  field_simp
  ring

theorem level_pos (hd : 0 < d) (hs : 0 < s) :
    0 < level f d s := level_pos_side hd ▸ Y_pos g (turn_pos.mpr hd) hs

theorem level_size (hs : 0 < s) (d : ℝ) :
    |level f d s| ≤ 2*f (√s) := by
  have go {x : ℝ} (hx : 0 < x) : |level f x s| ≤ 2*f (√s) := by
    rw [abs_of_pos (level_pos g hx hs),level_pos_side hx]
    exact Y_size g (turn_pos.mpr hx) hs
  rcases lt_trichotomy d 0 with hd|hd|hd
  · simpa only [level_neg,abs_neg] using go (neg_pos.mpr hd)
  · rw [hd,level_zero,abs_zero];exact (mul_pos (by norm_num) (g.pos (sqrt_pos.mpr hs))).le
  exact go hd

end MountainPasses.Ridge.Sector
