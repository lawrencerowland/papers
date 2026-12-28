import Grooves.Clearance
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- An antiderivative of the standard smooth transition. It is exactly
    constant to the left and exactly affine to the right. -/
def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, smoothTransition t

theorem primitive_d (x : ℝ) : HasDerivAt primitive (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable _ _)
    (smoothTransition.continuous.stronglyMeasurableAtFilter _ _) smoothTransition.continuousAt

@[fun_prop] theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (primitive_d x).differentiableAt,?_⟩
  rw [show deriv primitive = smoothTransition from funext fun x => (primitive_d x).deriv]
  exact smoothTransition.contDiff

theorem interval_slope {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x y : ℝ} (h : x < y) :
    ∃ c ∈ Ioo x y, f y - f x = deriv f c * (y-x) := by
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr h).ne').mp eq).symm⟩

theorem primitive_slope {x y : ℝ} (h : x < y) :
    ∃ c ∈ Ioo x y, primitive y - primitive x = smoothTransition c * (y-x) := by
  obtain ⟨c,hc,e⟩ := interval_slope primitive_smooth h
  exact ⟨c,hc,by rwa [(primitive_d c).deriv] at e⟩

theorem primitive_zero {x : ℝ} (h : x ≤ 0) : primitive x = 0 := by
  have hz : primitive 0 = 0 := by simp [primitive]
  rcases h.eq_or_lt with rfl|hl
  · exact hz
  obtain ⟨c,hc,e⟩ := primitive_slope hl
  rw [smoothTransition.zero_of_nonpos hc.2.le] at e
  linarith

theorem primitive_affine {x : ℝ} (h : 1 ≤ x) : primitive x = x-(1-primitive 1) := by
  rcases h.eq_or_lt with rfl|hl
  · ring
  obtain ⟨c,hc,e⟩ := primitive_slope hl
  rw [smoothTransition.one_of_one_le hc.1.le] at e
  linarith

theorem primitive_intermediate : primitive 1 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨c,hc,e⟩ := primitive_slope (zero_lt_one : (0:ℝ) < 1)
  rw [primitive_zero le_rfl,sub_zero,sub_zero,mul_one] at e
  exact e.symm ▸ (show smoothTransition c ∈ Ioo (0:ℝ) 1 from
    ⟨smoothTransition.pos_of_pos hc.1,smoothTransition.lt_one_of_lt_one hc.2⟩)

theorem primitive_inc {x y : ℝ} (h : x ≤ y) :
    0 ≤ primitive y - primitive x ∧ primitive y - primitive x ≤ y-x := by
  rcases h.eq_or_lt with rfl|hl
  · simp
  obtain ⟨c,_,e⟩ := primitive_slope hl
  rw [e]
  exact ⟨mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr h),
    mul_le_of_le_one_left (sub_nonneg.mpr h) (smoothTransition.le_one _)⟩

theorem primitive_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    primitive x < primitive y := by
  obtain ⟨c,hc,e⟩ := primitive_slope h
  exact sub_pos.mp (e.symm ▸ (mul_pos (smoothTransition.pos_of_pos (hx.trans_lt hc.1))
    (sub_pos.mpr h)))

end Sharp
end Grooves
