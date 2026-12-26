import Detours.Place

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

local notation "S" => Real.smoothTransition
variable {x y r w u v : ℝ} {n m : ℕ}

theorem product_diff (hy : |y| ≤ 1) (hu : |u| ≤ 1) (x v : ℝ) :
    |x*u-y*v| ≤ |x-y|+|u-v| := by
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu)
    (mul_le_of_le_one_left (abs_nonneg _) hy)

def tick (r : ℝ) := r + S (16*r-3) - S (13-16*r)

theorem curve_range (hy : y ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
    |curve x-curve y| ≤ tick y - tick x := by
  have h1 : |y-1/4| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hs (z : ℝ) : |S z| ≤ 1 := by
    rw [abs_of_nonneg (smoothTransition.nonneg z)]
    exact smoothTransition.le_one z
  have h2 : |(y-1/4)*S (16*y-3)| ≤ 1 := by rw [abs_mul];exact mul_le_one₀ h1 (abs_nonneg _) (hs _)
  have he := product_diff h2 (hs (13-16*x)) ((x-1/4)*S (16*x-3)) (S (13-16*y))
  have hg := product_diff h1 (hs (16*x-3)) (x-1/4) (S (16*y-3))
  have hh := he.trans (add_le_add hg le_rfl)
  rw [sub_sub_sub_cancel_right,abs_of_nonpos (sub_nonpos.mpr h),
    abs_of_nonpos (sub_nonpos.mpr (smoothTransition.monotone (by linarith : 16*x-3 ≤ 16*y-3))),
    abs_of_nonneg (sub_nonneg.mpr (smoothTransition.monotone (by linarith : 13-16*y ≤ 13-16*x)))] at hh
  unfold curve tick
  linarith

/-- Inverse radius coordinate. The y-coordinate of a slot decreases
from edge n to edge (n+1) as u increases from zero to one. -/
def within (n : ℕ) (t : ℝ) := 1/(4*((n:ℝ)+t))
def edge (n : ℕ) := within n 0
def slack (n : ℕ) := 400*S (edge n/2)

@[simp] theorem at_one (n : ℕ) : within n 1 = edge (n+1) := by simp [edge,within]
@[simp] theorem at_zero (n : ℕ) : within n 0 = edge n := rfl

theorem inward (hn : 0 < n) (hx : 0 ≤ x) (h : x ≤ y) : within n y ≤ within n x :=
  one_div_le_one_div_of_le (by positivity) (by linarith)

theorem earlier (hn : 0 < n) (h : n ≤ m) : edge m ≤ edge n := by
  unfold edge within
  apply one_div_le_one_div_of_le (by positivity)
  linarith [Nat.cast_le (α := ℝ) |>.mpr h]

theorem positive (hn : 0 < n) : 0 < edge n := by unfold edge within;positivity

theorem small (hn : 16 ≤ n) (hx : x ∈ Icc (0:ℝ) 1) :
    within n x ∈ Ioc (0:ℝ) (1/64) := by
  have hp : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := hx.1
  unfold within
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem phase_at (a : ℕ → ℝ) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    angle a (4*within n x) = a n*curve x := by
  have hv : (4*within n x)⁻¹ = n+x := by rw [within,mul_one_div,inv_div];ring
  rcases hx.2.eq_or_lt with rfl|he
  · have hc : cell (4*within n 1) = n+1 := by rw [cell,hv,← Nat.cast_add_one,Nat.floor_natCast]
    rw [angle,offset,hc,hv,Nat.cast_add_one,sub_self,curve_off (by norm_num [active] : (0:ℝ) ∉ active),
      curve_off (by norm_num [active] : (1:ℝ) ∉ active),mul_zero,mul_zero]
  have hc : cell (4*within n x) = n := by
    rw [cell,hv,Nat.floor_eq_iff (by have := hx.1;positivity)]
    exact ⟨by linarith [hx.1],by linarith⟩
  rw [angle,offset,hc,hv,add_sub_cancel_left]

end Route
end Waves
end Detours
