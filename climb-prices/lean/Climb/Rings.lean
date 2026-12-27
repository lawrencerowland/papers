import Climb.Formula
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


def side (x : ℝ) := ramp 1.2 2 x + ramp 1.2 2 (-x)
def long (y : ℝ) := ramp 0 1 y + ramp 0 1 (-y)
def layer (x y : ℝ) := 1 - (1-side x)*(1-long y)

def r0 := ramp 0 0.1
def r1 := ramp 0.1 0.2
def r2 := ramp 0.2 0.25
def r3 := ramp 0.25 0.35
def r4 := ramp 0.35 0.4
def r5 := ramp 0.4 0.5
def r6 := ramp 0.5 0.75
def r7 := ramp 0.75 1

def phase (k : ℕ) (t : ℝ) := 2 * Real.pi * (k:ℝ) * r3 t
def centre (k : ℕ) (t : ℝ) := 0.4 * (1 - Real.cos (phase k t))
def bump (x : ℝ) := 1 - ramp 0 0.0025 (x^2)
def window (y : ℝ) := ramp 0 (1/15) y
def openCost (k : ℕ) (x y t : ℝ) := 1 - bump (x-centre k t) * window y
def lift (b : Bool) (x y : ℝ) := if b then bump x * window (-y) else 0
def mark (u x : ℝ) := (x-u)^2/10

def core (p t : ℝ) := p + (1-p)*r0 t + r1 t + r2 t + r3 t + r4 t + r5 t + r6 t
def high (η p t : ℝ) := 800 - η * core p t - (400-7*η) * r7 t
def depth (η m t : ℝ) := (12-100*η)*(r1 t - r5 t)^2 + η*(150-100*m)*(r2 t - r4 t)
def pitch (x y : ℝ) := y * (1 - x^2/8)
def tilt (η x y t : ℝ) := 1 - η * r5 t * pitch x y
def raw (k : ℕ) (b : Bool) (η u x y t : ℝ) :=
  high η (mark u x) t - openCost k x y t * depth η (lift b x y) t * tilt η x y t
def zone (k : ℕ) (b : Bool) (η u x y : ℝ) := raw k b η u x y (layer x y)
def chart (k : ℕ) (b : Bool) (η u x y : ℝ) :=
  edge x * edge (y-1) * zone k b η u x y
def land (k : ℕ) (η : ℝ) (i : Bool) (p : Plane) :=
  edge p.1 * edge p.2 * (zone k (!i) η (-1) p.1 (1+p.2) +
    zone 0 i η 1 p.1 (1-p.2) - 400)

def Small (η : ℝ) := 0 < η ∧ η ≤ 0.0001

variable {x y a b t η : ℝ}

@[fun_prop] theorem side_smooth : ContDiff ℝ ∞ side := by unfold side; fun_prop
@[fun_prop] theorem long_smooth : ContDiff ℝ ∞ long := by unfold long; fun_prop
@[fun_prop] theorem layer_smooth : ContDiff ℝ ∞ (fun p : Plane => layer p.1 p.2) := by
  unfold layer
  fun_prop

@[fun_prop] theorem r0_smooth : ContDiff ℝ ∞ r0 := by unfold r0; fun_prop
@[fun_prop] theorem r1_smooth : ContDiff ℝ ∞ r1 := by unfold r1; fun_prop
@[fun_prop] theorem r2_smooth : ContDiff ℝ ∞ r2 := by unfold r2; fun_prop
@[fun_prop] theorem r3_smooth : ContDiff ℝ ∞ r3 := by unfold r3; fun_prop
@[fun_prop] theorem r4_smooth : ContDiff ℝ ∞ r4 := by unfold r4; fun_prop
@[fun_prop] theorem r5_smooth : ContDiff ℝ ∞ r5 := by unfold r5; fun_prop
@[fun_prop] theorem r6_smooth : ContDiff ℝ ∞ r6 := by unfold r6; fun_prop
@[fun_prop] theorem r7_smooth : ContDiff ℝ ∞ r7 := by unfold r7; fun_prop

@[fun_prop] theorem centre_smooth (k : ℕ) : ContDiff ℝ ∞ (centre k) := by
  unfold centre phase
  fun_prop
@[fun_prop] theorem bump_smooth : ContDiff ℝ ∞ bump := by unfold bump; fun_prop
@[fun_prop] theorem window_smooth : ContDiff ℝ ∞ window := by unfold window; fun_prop

theorem smooth (k : ℕ) (η : ℝ) (i : Bool) : ContDiff ℝ ∞ (land k η i) := by
  unfold land zone raw high core mark depth tilt pitch openCost lift layer
  cases i <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
    fun_prop

theorem side_abs (x : ℝ) : side x = ramp 1.2 2 |x| := by
  unfold side
  rcases le_total 0 x with h|h
  · rw [before (by norm_num) (by linarith : -x ≤ 1.2),add_zero,abs_of_nonneg h]
  rw [before (by norm_num) (by linarith : x ≤ 1.2),zero_add,abs_of_nonpos h]

theorem long_abs (y : ℝ) : long y = smoothTransition |y| := by
  unfold long
  rcases le_total 0 y with h|h
  · rw [before (by norm_num) (neg_nonpos.mpr h),add_zero,abs_of_nonneg h,ramp]
    simp
  rw [before (by norm_num) h,zero_add,abs_of_nonpos h,ramp]
  simp

theorem side_zero (h : |x| ≤ 1.2) : side x = 0 := by
  rw [side_abs,before (by norm_num) h]
theorem side_one (h : 2 ≤ |x|) : side x = 1 := by
  rw [side_abs,after (by norm_num) h]
theorem long_one (h : 1 ≤ |y|) : long y = 1 := by
  rw [long_abs,smoothTransition.one_of_one_le h]
theorem long_zero : long 0 = 0 := by simp [long_abs]
theorem side_range (x : ℝ) : side x ∈ Icc (0:ℝ) 1 := by
  rw [side_abs]
  exact ⟨ramp_nn ..,ramp_le ..⟩
theorem long_range (y : ℝ) : long y ∈ Icc (0:ℝ) 1 := by
  rw [long_abs]
  exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem layer_mid (h : |x| ≤ 1.2) (y : ℝ) : layer x y = long y := by
  rw [layer,side_zero h]
  ring
theorem layer_axis (x : ℝ) : layer x 0 = side x := by rw [layer,long_zero]; ring
theorem layer_end (x : ℝ) (h : 1 ≤ |y|) : layer x y = 1 := by
  rw [layer,long_one h]
  ring

theorem side_le (x y : ℝ) : side x ≤ layer x y := by
  unfold layer
  nlinarith [(long_range y).1,(side_range x).2]
theorem long_le (x y : ℝ) : long y ≤ layer x y := by
  unfold layer
  nlinarith [(side_range x).1,(long_range y).2]
theorem layer_range (x y : ℝ) : layer x y ∈ Icc (0:ℝ) 1 :=
  ⟨(side_range x).1.trans (side_le x y),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr (side_range x).2) (sub_nonneg.mpr (long_range y).2))⟩

end Climb.Ring
