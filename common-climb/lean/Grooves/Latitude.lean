import Grooves.Fan
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Fan
variable (A : Fan) {j i : ℕ} {x y z : ℝ} {u v p q : Plane}

def tip (j : ℕ) : Plane := (A.c j,√(1-A.c j^2))
def long (j : ℕ) (x : ℝ) := (x-A.c j)/(1-A.c j*x)
def lat (j : ℕ) (u : Plane) := u.2 * √(1-A.c j^2)/(1-A.c j*u.1)
def opening (j : ℕ) (u : Plane) := A.lat j u * A.weight j u.1

theorem centre_sq (hj : j < A.J) : 0 < 1-A.c j^2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (A.centre_bound hj)
  nlinarith

theorem tip_unit (hj : j < A.J) : rho (A.tip j) = 1 := by
  simp only [tip,rho,Real.sq_sqrt (A.centre_sq hj).le,add_sub_cancel,Real.sqrt_one]

theorem den (hj : j < A.J) (hx : |x| ≤ 1) : 0 < 1-A.c j*x := by
  have he := abs_mul (A.c j) x
  exact sub_pos.mpr (((le_abs_self _).trans_eq he).trans_lt
    ((mul_le_of_le_one_right (abs_nonneg _) hx).trans_lt (A.centre_bound hj)))

theorem long_incr (hj : j < A.J) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : x < y) :
    A.long j x < A.long j y := by
  rw [long,long,div_lt_div_iff₀ (A.den hj hx) (A.den hj hy)]
  linarith only [mul_pos (sub_pos.mpr h) (A.centre_sq hj)]

theorem long_zero (j : ℕ) : A.long j (A.c j) = 0 := by simp [long]

theorem unit_id (hj : j < A.J) (hu : rho u = 1) :
    A.long j u.1 ^ 2 + A.lat j u ^ 2 = 1 := by
  have hd := A.den hj ((rho_x _).trans_eq hu)
  have h := rho_sq u
  rw [hu] at h
  rw [long,lat,div_pow,div_pow,mul_pow,Real.sq_sqrt (A.centre_sq hj).le]
  rw [← add_div,div_eq_iff (pow_ne_zero 2 hd.ne')]
  linear_combination (A.c j^2-1)*h

theorem lat_bounds (hj : j < A.J) (hu : rho u = 1) : |A.lat j u| ≤ 1 := by
  nlinarith [A.unit_id hj hu,sq_nonneg (A.long j u.1),sq_abs (A.lat j u)]

theorem lat_pos (hj : j < A.J) (hu : rho u = 1) (hy : 0 ≤ u.2) : 0 ≤ A.lat j u :=
  div_nonneg (mul_nonneg hy (Real.sqrt_nonneg _)) (A.den hj ((rho_x _).trans_eq hu)).le

theorem tip_full (hj : j < A.J) : A.opening j (A.tip j) = 1 := by
  change (√(1-A.c j^2)*√(1-A.c j^2)/(1-A.c j*A.c j)) * A.weight j (A.c j) = _
  rw [A.weight_peak hj,mul_one,Real.mul_self_sqrt (A.centre_sq hj).le,← sq,div_self (A.centre_sq hj).ne']

theorem opening_reflect (j : ℕ) (u : Plane) :
    A.opening j (reflect u) = -A.opening j u := by simp [opening,lat,reflect,neg_div]

theorem opening_bounds (hj : j < A.J) (hu : rho u = 1) :
    |A.opening j u| ≤ 1 ∧ |A.opening j u| ≤ A.extra j u.1+A.e := by
  obtain ⟨h,h₁,h₂⟩ := A.weight_bounds hj u.1
  rw [opening,abs_mul,abs_of_pos h]
  have hb := mul_le_of_le_one_left h.le (A.lat_bounds hj hu)
  exact ⟨hb.trans h₁,hb.trans h₂⟩

theorem opening_smoothAt (hj : j < A.J) (hu : u ∈ unitBox) :
    ContDiffAt ℝ ∞ (A.opening j) u := by
  unfold opening lat weight extra
  apply ContDiffAt.mul
  · exact ContDiffAt.div (by fun_prop) (by fun_prop) (A.den hj (abs_le.mpr hu.1)).ne'
  fun_prop

end Fan

end Sharp
end Grooves
