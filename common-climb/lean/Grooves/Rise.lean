import Grooves.Primitive
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- A smooth unit rise on [0,1] with derivative bounded by 1+e. -/
def rise (e x : ℝ) := e * (primitive (((1+e)*x)/e) - primitive (((1+e)*x-1)/e))

variable {e x y a b : ℝ}

@[fun_prop] theorem rise_smooth (e : ℝ) : ContDiff ℝ ∞ (rise e) := by
  unfold rise
  fun_prop

theorem rise_lo (he : 0 < e) (hx : x ≤ 0) : rise e x = 0 := by
  have ha : (1+e)*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hx
  rw [rise,primitive_zero (div_nonpos_of_nonpos_of_nonneg ha he.le),
      primitive_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
  ring

theorem rise_hi (he : 0 < e) (hx : 1 ≤ x) : rise e x = 1 := by
  have ha : 1+e ≤ (1+e)*x := le_mul_of_one_le_right (by linarith) hx
  rw [rise,primitive_affine ((le_div_iff₀ he).mpr (by linarith)),
    primitive_affine ((le_div_iff₀ he).mpr (by linarith))]
  field_simp
  ring

theorem rise_deriv (he : 0 < e) (x : ℝ) :
    deriv (rise e) x = (1+e) * (smoothTransition (((1+e)*x)/e) -
      smoothTransition (((1+e)*x-1)/e)) := by
  have hu := ((hasDerivAt_id' x).const_mul (1+e)).div_const e
  have hv := (((hasDerivAt_id' x).const_mul (1+e)).sub_const 1).div_const e
  have h := (((primitive_d _).comp x hu).sub ((primitive_d _).comp x hv)).const_mul e
  refine h.deriv.trans ?_
  field_simp

theorem rise_range (he : 0 < e) (x : ℝ) : deriv (rise e) x ∈ Icc (0:ℝ) (1+e) := by
  rw [rise_deriv he]
  have hp : 0 ≤ 1+e := by positivity
  refine ⟨mul_nonneg hp (sub_nonneg.mpr (smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) he.le))),mul_le_of_le_one_right hp ?_⟩
  linarith [smoothTransition.le_one (((1+e)*x)/e),
    smoothTransition.nonneg (((1+e)*x-1)/e)]

theorem rise_pos (he : 0 < e) (hu : e ≤ 1) (h : x ∈ Ioo (0:ℝ) 1) :
    0 < deriv (rise e) x := by
  rw [rise_deriv he]
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  rcases le_total ((1+e)*x) 1 with h₁|h₁
  · rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) he.le)]
    exact smoothTransition.pos_of_pos (div_pos (mul_pos (by positivity) h.1) he)
  rw [smoothTransition.one_of_one_le (show 1 ≤ ((1+e)*x)/e from (le_div_iff₀ he).mpr (by linarith))]
  apply smoothTransition.lt_one_of_lt_one
  rw [div_lt_iff₀ he]
  nlinarith [h.2]

theorem rise_strict (he : 0 < e) (hu : e ≤ 1) :
    StrictMonoOn (rise e) (Icc (0:ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (rise_smooth e).continuous.continuousOn ?_
  rw [interior_Icc]
  exact fun _ h => rise_pos he hu h

theorem rise_mono (he : 0 < e) : Monotone (rise e) :=
  monotone_of_deriv_nonneg ((rise_smooth _).differentiable (by simp))
    (fun t => (rise_range he t).1)

theorem rise_bounds (he : 0 < e) (x : ℝ) : rise e x ∈ Icc (0:ℝ) 1 := by
  have hl := rise_mono he (min_le_left x 0)
  have hh := rise_mono he (le_max_left x 1)
  rw [rise_lo he (min_le_right _ _)] at hl
  rw [rise_hi he (le_max_right _ _)] at hh
  exact ⟨hl,hh⟩

theorem rise_lip (he : 0 < e) (x y : ℝ) :
    |rise e x-rise e y| ≤ (1+e)*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f:=rise e) (s:=univ)
    (fun u _ => (rise_smooth e).differentiable (by simp) u)
    (fun u _ => (show ‖deriv (rise e) u‖ ≤ 1+e by
      rw [Real.norm_eq_abs,abs_of_nonneg (rise_range he u).1]
      exact (rise_range he u).2)) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

end Sharp
end Grooves
