import Water.Sites

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! Rotations by a fixed angle near the centre, omitted near the edge.
The compactly supported transformations preserve both marked summits. -/

def spin (A : Spiral.Ring) (θ : ℝ) (z : ℂ) : ℂ :=
  A.c + cis (θ*(1-A.phase z/(4*π))) * (z-A.c)

variable (A : Spiral.Ring) (θ : ℝ) {z : ℂ}

theorem spin_smooth : ContDiff ℝ ∞ (spin A θ) :=
  contDiff_const.add ((cis_smooth.comp (contDiff_const.mul
    (contDiff_const.sub (A.phase_smooth.div_const _)))).mul
      (contDiff_id.sub contDiff_const))

theorem spin_rad (z : ℂ) : ‖spin A θ z - A.c‖ = ‖z-A.c‖ := by simp [spin]

theorem spin_phase (z : ℂ) : A.phase (spin A θ z) = A.phase z := by
  rw [Spiral.Ring.phase,spin_rad,Spiral.Ring.phase]

theorem spin_inner (h : ‖z-A.c‖ ≤ A.p) :
    spin A θ z = A.c + cis θ * (z-A.c) := by
  rw [spin,A.phase_inner h,zero_div,sub_zero,mul_one]

theorem spin_outer (h : A.q ≤ ‖z-A.c‖) : spin A θ z = z := by
  rw [spin,A.phase_outer h,div_self (by positivity : (4:ℝ)*π ≠ 0),
    sub_self,mul_zero,cis_zero,one_mul,add_sub_cancel]

theorem spin_turn (z : ℂ) : spin A (-(4*π)) z = A.turn z := by
  have hf : cis (-(4*π)) = 1 := by
    have h := cis_add (-(4*π)) (4*π)
    simpa using h.symm
  have he : -(4*π)*(1-A.phase z/(4*π)) = -(4*π)+A.phase z := by
    have hp := Real.pi_pos
    field_simp;ring
  rw [spin,he,cis_add,hf,one_mul,Spiral.Ring.turn]

theorem spin_rev (z : ℂ) : spin A (-θ) (spin A θ z) = z := by
  rw [spin,spin_phase,spin,add_sub_cancel_left,← mul_assoc,← cis_add,neg_mul,
    neg_add_cancel,cis_zero,one_mul,add_sub_cancel]

def rotation : ℂ ≃ₜ ℂ :=
  ⟨⟨spin A θ,spin A (-θ),spin_rev A θ,fun z => by
    simpa using spin_rev A (-θ) z⟩,(spin_smooth A θ).continuous,
    (spin_smooth A (-θ)).continuous⟩

structure Fits (A : Spiral.Ring) : Prop where
  fits : ∀ z : ℂ, ‖z-A.c‖ ≤ A.q → xy z ∈ Paired.Sard.inner
  left : A.q ≤ ‖xy.symm (-1,-1)-A.c‖
  right : A.q ≤ ‖xy.symm (1,1)-A.c‖

theorem fits_axle {h : ℝ} (hh : h ∈ rangeCentre) (he : A.c = axle h)
    (hr : A.q ≤ 7/20) : Fits A := by
  refine ⟨fun z hz => band_inside hh (by rw [← he];exact hz.trans hr),?_,?_⟩
  · rw [he]
    apply le_trans _ (abs_coordinate _ _).1
    simp only [xy,Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.ofReal_re,
      Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    norm_num
    linarith
  rw [he]
  apply le_trans _ (abs_coordinate _ _).1
  norm_num [xy]
  linarith

def planeTurn : Plane ≃ₜ Plane :=
  (xy.symm.toHomeomorph.trans (rotation A θ)).trans xy.toHomeomorph

theorem planeTurn_eq (p : Plane) : planeTurn A θ p = xy (spin A θ (xy.symm p)) := rfl

theorem movement (hf : Fits A) (p : Plane) :
    planeTurn A θ p = p ∨ (p ∈ Paired.Sard.inner ∧ planeTurn A θ p ∈ Paired.Sard.inner) := by
  rcases le_total A.q ‖xy.symm p-A.c‖ with h|h
  · left
    rw [planeTurn_eq,spin_outer A θ h,xy.apply_symm_apply]
  right
  have hh := hf.fits _ h
  rw [xy.apply_symm_apply] at hh
  exact ⟨hh,hf.fits _ ((spin_rad A θ _).trans_le h)⟩

def rotateDisk (hf : Fits A) : Warp where
  map := planeTurn A θ
  smooth := xy.contDiff.comp ((spin_smooth A θ).comp xy.symm.contDiff)
  backward := xy.contDiff.comp ((spin_smooth A (-θ)).comp xy.symm.contDiff)
  square := by
    intro z
    rcases movement A θ hf z with h|h
    · rw [h]
    exact iff_of_true (inner_sub h.2) (inner_sub h.1)
  inside := by
    intro z
    rcases movement A θ hf z with h|h
    · rw [h]
    exact iff_of_true h.2 h.1
  left := by rw [planeTurn_eq,spin_outer A θ hf.left,xy.apply_symm_apply]
  right := by rw [planeTurn_eq,spin_outer A θ hf.right,xy.apply_symm_apply]

theorem rotate_apply (hf : Fits A) (z : ℂ) :
    (rotateDisk A θ hf).map (xy z) = xy (spin A θ z) := by
  change planeTurn A θ (xy z) = _
  rw [planeTurn_eq,xy.symm_apply_apply]

theorem cis_quarter : cis (π/2) = Complex.I := by
  rw [cis,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

end Water.Trade
