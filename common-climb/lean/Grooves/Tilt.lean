import Grooves.FixedRecord
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- The short individual routes leave a summit on opposite sides of a
    slightly bent diagonal. The angle is independent of the pulse train. -/
structure Tilt where
  fan : Fan
  β : ℝ
  bp : 0 < β
  small : β ≤ 1/8
  neg : fan.c 0 < 0
  eq : β*(-fan.c 0) = √(1-fan.c 0^2)

namespace Tilt
variable (A : Tilt) {e : ℝ}

theorem choose (he : 0 < e) : ∃ A : Tilt, 6*A.β ≤ e := by
  let b := min (1/8) (e/6)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (8/b^2+2)
  have hh : 2 < (J:ℝ) := by linarith [show (0:ℝ) < 8/b^2 by positivity]
  let F : Fan := ⟨J,by exact_mod_cast (by linarith : (0:ℝ) < J),1,zero_lt_one,le_rfl⟩
  have hF : (J:ℝ)*(F.c 0+1)=1 := by simpa [show F.J=J from rfl] using F.centre_eq 0
  have hn : F.c 0 < -(1/2) := by
    apply lt_of_mul_lt_mul_left _ (by linarith : (0:ℝ) ≤ J)
    linarith
  have hp := F.centre_sq F.positive
  have he₁ : 0 < -F.c 0 := by linarith
  let u := √(1-F.c 0^2)/(-F.c 0)
  have hu : 0 < u := div_pos (Real.sqrt_pos.mpr hp) he₁
  have he₂ : u*(-F.c 0) = √(1-F.c 0^2) := div_mul_cancel₀ _ he₁.ne'
  have h₁ : 8/b^2 < J := by linarith
  have h₂ := (div_lt_iff₀ (by positivity : 0 < b^2)).mp h₁
  have h₃ : 8*(F.c 0+1) < b^2 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : (0:ℝ) ≤ J)
    linarith
  have h₄ : 1-F.c 0^2 ≤ 2*(F.c 0+1) := by nlinarith [sq_nonneg (F.c 0+1)]
  have hle : u ≤ b := by
    apply le_of_mul_le_mul_right _ he₁
    rw [he₂]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/4 ≤ (-F.c 0)^2 by nlinarith) (sq_nonneg b)]
  exact ⟨⟨F,u,hu,hle.trans (min_le_left _ _),by linarith,he₂⟩,by
    change 6*u ≤ e
    linarith [hle.trans (min_le_right _ _)]⟩

def axis (x : ℝ) := x*(1-Real.smoothTransition (10*(x^2-1.25)))
def offset (x y : ℝ) := y-axis x
def probe (p : Plane) : Plane := (p.1^2-1,offset p.1 p.2)
def r2 (x y : ℝ) := (x^2-1)^2+offset x y^2
def bare (x y : ℝ) := crown x - offset x y ^ 2
def cut (B : Pulse) (p : Plane) :=
  B.b (r2 p.1 p.2)*(1-A.fan.opening 0 (direction (probe p)))
def mapH (B : Pulse) (p : Plane) := edge p.1*edge p.2*(bare p.1 p.2-A.cut B p)

theorem axis_odd (x : ℝ) : axis (-x) = -axis x := by simp [axis]
theorem axis_id {x : ℝ} (h : x^2 ≤ 1.25) : axis x = x := by
  rw [axis,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero,mul_one]

theorem axis_bound (x : ℝ) : |axis x| ≤ 1.2 := by
  unfold axis
  rcases le_total (1:ℝ) (10*(x^2-1.25)) with h|h
  · rw [Real.smoothTransition.one_of_one_le h];norm_num
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (sub_le_self _ (Real.smoothTransition.nonneg _))).trans (by nlinarith [sq_abs x])

@[fun_prop] theorem axis_smooth : ContDiff ℝ ∞ axis := by unfold axis;fun_prop
@[fun_prop] theorem probe_smooth : ContDiff ℝ ∞ probe := by unfold probe offset;fun_prop
theorem r2_smooth : ContDiff ℝ ∞ (fun p : Plane => r2 p.1 p.2) := by
  unfold r2 offset
  fun_prop

theorem rho2 (p : Plane) : rho (probe p)^2 = r2 p.1 p.2 := rho_sq _
theorem r2_nn (x y : ℝ) : 0 ≤ r2 x y := by unfold r2;positivity

end Tilt

end Sharp
end Grooves
