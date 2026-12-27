import Climb.Range
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


/-- A norm invariant under sign changes and coordinate exchange, in axis units. -/
structure Ruler where
  norm : ℝ → ℝ → ℝ
  continuous : Continuous (fun p : Plane => norm p.1 p.2)
  unit : norm 1 0 = 1
  reflect : ∀ x y, norm x y = norm |x| |y|
  swap : ∀ x y, norm x y = norm y x
  scale : ∀ a : ℝ, 0 ≤ a → ∀ x y, norm (a*x) (a*y) = a*norm x y
  triangle : ∀ x y u v, norm (x+u) (y+v) ≤ norm x y + norm u v

variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}

def euclidean : Ruler where
  norm x y := Real.sqrt (x^2+y^2)
  continuous := by fun_prop
  unit := by norm_num
  reflect := by intro x y;rw [sq_abs,sq_abs]
  swap := by intro x y;rw [add_comm]
  scale := by
    intro a ha x y
    rw [mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
  triangle := by
    intro x y u v
    have h (a b : ℝ) : ‖(⟨a,b⟩ : ℂ)‖ = Real.sqrt (a^2+b^2) := by
      rw [Complex.norm_def,Complex.normSq_apply]
      simp only [pow_two]
    rw [← h,← h,← h]
    exact norm_add_le (⟨x,y⟩ : ℂ) (⟨u,v⟩ : ℂ)

def coordinate : Ruler where
  norm x y := |x|+|y|
  continuous := by fun_prop
  unit := by norm_num
  reflect := by intro x y;rw [abs_abs,abs_abs]
  swap := by intro x y; rw [add_comm]
  scale := by intro a ha x y;rw [abs_mul,abs_mul,abs_of_nonneg ha,mul_add]
  triangle := by intro x y u v; linarith [abs_add_le x u,abs_add_le y v]

namespace Ruler
variable (N : Ruler)

def diag := N.norm 1 1
def step (p q : Plane) := N.norm (p.1-q.1) (p.2-q.2)

theorem axis (x) : N.norm x 0 = |x| := by
  rw [N.reflect,abs_zero]
  simpa only [mul_one,mul_zero,N.unit] using N.scale |x| (abs_nonneg _) 1 0

theorem straight (y) : N.norm 0 y = |y| := by rw [N.swap,N.axis]

theorem along (x) : N.norm x x = |x| * N.diag := by
  rw [N.reflect]
  simpa only [mul_one] using N.scale |x| (abs_nonneg _) 1 1

theorem upper (x y) : N.norm x y ≤ |x|+|y| := by
  simpa only [add_zero,zero_add,N.axis,N.straight] using N.triangle x 0 0 y

theorem horiz (x y) : |x| ≤ N.norm x y := by
  have h := N.triangle x y x (-y)
  have hh : N.norm x (-y) = N.norm x y := by rw [N.reflect,N.reflect x y,abs_neg]
  rw [hh,add_neg_cancel,N.axis,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith
theorem vert (x y) : |y| ≤ N.norm x y := by rw [N.swap];exact N.horiz y x
theorem diag_range : N.diag ∈ Icc (1:ℝ) 2 := by
  unfold diag
  exact ⟨by simpa using N.horiz 1 1,by have hh := N.upper 1 1;norm_num at hh;exact hh⟩

theorem diagonal (x y) : N.diag*(|x|+|y|) ≤ 2*N.norm x y := by
  have h := N.triangle |x| |y| |y| |x|
  rw [add_comm |y| |x|,N.along,abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)),
    N.swap |y| |x|,← N.reflect] at h
  linarith

theorem slant (x : ℝ) : N.norm x (x/4) ≤ (0.75+0.25*N.diag)*|x| := by
  have h := N.triangle (x/4) (x/4) (3*x/4) 0
  rw [show x/4+3*x/4 = x by ring,add_zero,N.along,N.axis,abs_div,abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 3),abs_of_pos (by norm_num : (0:ℝ) < 4)] at h
  linarith

theorem step_comm (p q : Plane) : N.step p q = N.step q p := by
  rw [step,step,N.reflect,N.reflect (q.1-p.1),abs_sub_comm p.1,abs_sub_comm p.2]
theorem step_triangle (p q z : Plane) : N.step p z ≤ N.step p q + N.step q z := by
  simpa only [step,sub_add_sub_cancel] using
    N.triangle (p.1-q.1) (p.2-q.2) (q.1-z.1) (q.2-z.2)

theorem step_le (p q : Plane) : N.step p q ≤ span p q := N.upper _ _
theorem le_step (p q : Plane) : span p q ≤ 2*N.step p q := by
  unfold span step
  linarith [N.horiz (p.1-q.1) (p.2-q.2),N.vert (p.1-q.1) (p.2-q.2)]

end Ruler

end Climb.Map
