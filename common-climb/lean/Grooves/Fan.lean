import Grooves.Direction
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- Directions in one cycle of openings. The j-th cell expands smoothly
    in a neighbourhood of its opening. The extra widths add up to one. -/
structure Fan where
  J : ℕ
  positive : 0 < J
  e : ℝ
  ep : 0 < e
  es : e ≤ 1

namespace Fan
variable (A : Fan) {j i : ℕ} {x y z : ℝ} {u v p q : Plane}

def c (j : ℕ) := (2*j+1-(A.J:ℝ))/(A.J:ℝ)
def shift (j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 0 else if A.J ≤ j then 1 else rise 1 (1/2+2*j-A.J*(x+1))
def extra (j : ℕ) (x : ℝ) := A.shift (j+1) x-A.shift j x
def weight (j : ℕ) (x : ℝ) := A.e+(1-A.e)*A.extra j x

theorem Jp : 0 < (A.J:ℝ) := by exact_mod_cast A.positive
theorem centre_eq (j : ℕ) : (A.J:ℝ)*(A.c j+1) = 2*j+1 := by
  have := A.Jp
  unfold c
  field_simp
  ring

theorem centre_bound (hj : j < A.J) : |A.c j| < 1 := by
  have h : (j:ℝ)+1 ≤ A.J := by exact_mod_cast hj
  have hh := A.centre_eq j
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ A.Jp.le <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem shift_zero (x : ℝ) : A.shift 0 x = 0 := by simp [shift]
theorem shift_last (x : ℝ) : A.shift A.J x = 1 := by simp [shift,A.positive.ne']
@[fun_prop] theorem shift_smooth (j : ℕ) : ContDiff ℝ ∞ (A.shift j) := by
  unfold shift
  by_cases h : j = 0
  · simp only [h,↓reduceIte];fun_prop
  by_cases k : A.J ≤ j <;> simp only [h,k,↓reduceIte] <;> fun_prop

theorem shift_anti (j : ℕ) : Antitone (A.shift j) := by
  intro x y h
  unfold shift
  split
  · exact le_rfl
  split
  · exact le_rfl
  exact rise_mono zero_lt_one (by linarith [mul_le_mul_of_nonneg_left h A.Jp.le])

theorem shift_bounds (j : ℕ) (x : ℝ) : A.shift j x ∈ Icc (0:ℝ) 1 := by
  unfold shift
  split
  · exact ⟨le_rfl,zero_le_one⟩
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact rise_bounds zero_lt_one _

theorem shift_left (h : x ≤ A.c j) : A.shift (j+1) x = 1 := by
  simp only [shift,Nat.succ_ne_zero,↓reduceIte]
  split
  · rfl
  apply rise_hi zero_lt_one
  push_cast
  linarith [A.centre_eq j,mul_le_mul_of_nonneg_left h A.Jp.le]

theorem shift_right (hj : j < A.J) (h : A.c j ≤ x) : A.shift j x = 0 := by
  simp only [shift,not_le.mpr hj,↓reduceIte]
  split
  · rfl
  exact rise_lo zero_lt_one (by linarith [A.centre_eq j,mul_le_mul_of_nonneg_left h A.Jp.le])

theorem extra_bounds (hj : j < A.J) (x : ℝ) : A.extra j x ∈ Icc (0:ℝ) 1 := by
  unfold extra
  refine ⟨sub_nonneg.mpr ?_,by linarith [(A.shift_bounds j x).1,(A.shift_bounds (j+1) x).2]⟩
  rcases le_total x (A.c j) with h|h
  · rw [A.shift_left h];exact (A.shift_bounds _ _).2
  rw [A.shift_right hj h];exact (A.shift_bounds _ _).1

theorem weight_peak (hj : j < A.J) : A.weight j (A.c j) = 1 := by
  rw [weight,extra,A.shift_left le_rfl,A.shift_right hj le_rfl]
  ring

theorem weight_bounds (hj : j < A.J) (x : ℝ) :
    0 < A.weight j x ∧ A.weight j x ≤ 1 ∧ A.weight j x ≤ A.extra j x+A.e := by
  obtain ⟨hl,hr⟩ := A.extra_bounds hj x
  unfold weight
  exact ⟨by nlinarith [A.ep,A.es],by nlinarith [A.es],by nlinarith [A.ep]⟩

theorem weight_left (h : x ≤ y) (hy : y ≤ A.c j) : A.weight j x ≤ A.weight j y := by
  unfold weight extra
  rw [A.shift_left (h.trans hy),A.shift_left hy]
  gcongr
  · exact sub_nonneg.mpr A.es
  exact A.shift_anti _ h

theorem weight_right (hj : j < A.J) (hx : A.c j ≤ x) (h : x ≤ y) :
    A.weight j y ≤ A.weight j x := by
  unfold weight extra
  rw [A.shift_right hj (hx.trans h),A.shift_right hj hx]
  gcongr
  · exact sub_nonneg.mpr A.es
  exact A.shift_anti _ h

end Fan

end Sharp
end Grooves
