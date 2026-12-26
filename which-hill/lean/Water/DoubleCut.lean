import Water.SmallChord

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

/-! Both cuts agree as signed displacements, so even the complete
profiles across the two hills agree. -/

theorem locked_phases (hk : Grid k) (hu : u ∈ Ioo (97:ℝ) 98)
    (hv : v ∈ Ioo (99:ℝ) 99.2)
    (hm : ∃ m : ℤ, k*v = √k+m*(2*π))
    (he : (1+RootRidge.bonus u*(√(k+spacing))⁻¹)*sin (edgeAngle k) = wave spacing v) :
    sin (k*v) = 0 ∧ unitShift k u = unitShift k v ∧
      unitShift (k+spacing) u = unitShift (k+spacing) v := by
  obtain ⟨m,hm⟩ := hm
  have hs : sin (k*v) = 0 := by rw [hm,sin_add_int_mul_two_pi,hk.still]
  have hh : 128 ≤ k+spacing := by linarith [hk.big,spacing_ok.1]
  have h₁ : u ≤ 99 := by linarith [hu.2]
  refine ⟨hs,?_,?_⟩
  · rw [slow_zero hk h₁,fast_site (by linarith [hk.big]) hv.1.le,hs,mul_zero]
  have ht : sin ((k+spacing)*v) = cos (√k)*sin (spacing*v) := by
    rw [add_mul,sin_add,hs,hm,cos_add_int_mul_two_pi]
    ring
  have h₂ : sin (√(k+spacing)) = cos (√k)*sin (edgeAngle k) := by
    rw [show √(k+spacing) = √k + edgeAngle k by unfold edgeAngle;ring,
      sin_add,hk.still]
    ring
  rw [fast_site hh hv.1.le,ht,unitShift,slow_at h₁ hh,amplitude,RootRidge.gain_one hu.2.le,h₂]
  calc
    _ = cos (√k)*((1+RootRidge.bonus u*(√(k+spacing))⁻¹)*sin (edgeAngle k)) := by ring
    _ = _ := by rw [he,wave];ring

theorem matching_cut (hk : 128 ≤ k) (hu : u ≤ 99) (hv : 99 ≤ v)
    (he : unitShift k u = unitShift k v) (y : ℝ) :
    landscape u (k⁻¹,y) = landscape v (k⁻¹,y) := by
  have hx : k⁻¹ ≤ 1/128 := by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) hk
  have ht : RootRidge.wave u k⁻¹ = Thread.wave v k⁻¹ := by
    rw [unitShift,unitShift,early hu,late hv,RootRidge.centre_near u hx,Thread.centre_near v hx] at he
    linarith
  rw [SixCases.left hu,SixCases.right hv,Thread.fibre,
    show RootRidge.terrain u = (RootRidge.rule u).terrain from rfl,RowLaw.fibre]
  change Last.hill (RootRidge.setting u k⁻¹) _ = _
  rw [RootRidge.setting,Thread.setting,ht]

end Water.Track
