import Grooves.Primitive
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- A symmetric smooth maximum, equal to the larger argument once
    they differ by at least e. Its Lipschitz constant for the sup norm is one. -/
def joinH (e x y : ℝ) :=
  (x+y+e*(primitive ((x-y)/e)+primitive ((y-x)/e)+(1-primitive 1)))/2

variable {e x y a b k : ℝ}

@[fun_prop] theorem joinH_smooth (e : ℝ) :
    ContDiff ℝ ∞ (fun p : Plane => joinH e p.1 p.2) := by
  unfold joinH
  fun_prop

theorem joinH_comm (e x y : ℝ) : joinH e x y = joinH e y x := by
  unfold joinH
  ring

theorem joinH_left (he : 0 < e) (h : y+e ≤ x) : joinH e x y = x := by
  unfold joinH
  rw [primitive_zero (div_nonpos_of_nonpos_of_nonneg (by linarith : y-x ≤ 0) he.le),
    primitive_affine ((le_div_iff₀ he).mpr (by linarith))]
  field_simp
  ring

theorem joinH_right (he : 0 < e) (h : x+e ≤ y) : joinH e x y = y :=
  (joinH_comm _ _ _).trans (joinH_left he h)

theorem joinH_add (e x y k : ℝ) : joinH e (x+k) (y+k) = joinH e x y+k := by
  unfold joinH
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  ring

theorem joinH_mono_left (he : 0 < e) (h : x ≤ a) (y : ℝ) :
    joinH e x y ≤ joinH e a y := by
  have h1 := (primitive_inc (div_le_div_of_nonneg_right
    (show x-y ≤ a-y by linarith) he.le)).1
  have h2 := (primitive_inc (div_le_div_of_nonneg_right
    (show y-a ≤ y-x by linarith) he.le)).2
  have h3 := mul_le_mul_of_nonneg_left h2 he.le
  rw [mul_sub e ((y-x)/e),mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne'] at h3
  unfold joinH
  linarith [mul_nonneg he.le h1]

theorem joinH_mono (he : 0 < e) (h : x ≤ a) (h' : y ≤ b) :
    joinH e x y ≤ joinH e a b := by
  apply (joinH_mono_left he h y).trans
  rw [joinH_comm e a y,joinH_comm e a b]
  exact joinH_mono_left he h' a

theorem joinH_strict (he : 0 < e) (h : x < a) (h' : y < b) :
    joinH e x y < joinH e a b := by
  let t := min (a-x) (b-y)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have hv := joinH_mono he (show x+t ≤ a by linarith [show t ≤ a-x from min_le_left _ _])
    (show y+t ≤ b by linarith [show t ≤ b-y from min_le_right _ _])
  rw [joinH_add] at hv
  linarith

theorem joinH_bounds (he : 0 < e) (x y : ℝ) :
    max x y ≤ joinH e x y ∧ joinH e x y ≤ max x y+e := by
  have h1 := joinH_mono he (le_refl x) (min_le_right (x-e) y)
  have h2 := joinH_mono he (min_le_right (y-e) x) (le_refl y)
  rw [joinH_left he (by linarith [min_le_left (x-e) y] : min (x-e) y+e ≤ x)] at h1
  rw [joinH_right he (by linarith [min_le_left (y-e) x] : min (y-e) x+e ≤ y)] at h2
  refine ⟨max_le h1 h2, (joinH_mono he (le_max_left x y) (le_max_right x y)).trans ?_⟩
  unfold joinH
  rw [sub_self,zero_div,primitive_zero le_rfl]
  linarith [mul_nonneg he.le primitive_intermediate.1.le]

theorem joinH_lip (he : 0 < e) (h : |x-a| ≤ k) (h' : |y-b| ≤ k) :
    |joinH e x y-joinH e a b| ≤ k := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp h'
  have u := joinH_mono he (show x ≤ a+k by linarith) (show y ≤ b+k by linarith)
  have v := joinH_mono he (show a ≤ x+k by linarith) (show b ≤ y+k by linarith)
  rw [joinH_add] at u v
  rw [abs_le]
  constructor <;> linarith

end Sharp
end Grooves
