import MountainPasses.Family
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient ContDiff
namespace Water
namespace Spiral

/-! A smooth rotation of each centred circle. It is the identity
both inside and outside the chosen annulus. Along any line of sight
that crosses the annulus from the inside the rotated position visits
any specified radial segment, even if the line misses the centre. -/

def cis (θ : ℝ) := Complex.exp (θ * Complex.I)

@[simp] theorem cis_norm (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]
@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
@[simp] theorem cis_two : cis (2*π) = 1 := by
  simp only [cis,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
@[simp] theorem cis_four : cis (4*π) = 1 := by
  rw [show (4:ℝ)*π = 2*π+2*π by ring,cis_add,cis_two,one_mul]

theorem cis_smooth : ContDiff ℝ ∞ cis :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

structure Ring where
  c : ℂ
  p : ℝ
  q : ℝ
  pos : 0 < p
  lt : p < q

namespace Ring

def phase (A : Ring) (z : ℂ) : ℝ :=
  4*π * Real.smoothTransition ((‖z - A.c‖^2-A.p^2)/(A.q^2-A.p^2))
def turn (A : Ring) (z : ℂ) := A.c + cis (A.phase z)*(z-A.c)
def undo (A : Ring) (z : ℂ) := A.c + cis (-A.phase z)*(z-A.c)

variable (A : Ring) {x z : ℂ}

theorem phase_smooth : ContDiff ℝ ∞ A.phase := by
  have hh : ContDiff ℝ ∞ (fun z : ℂ => ‖z - A.c‖^2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.mul (ht.comp ((hh.sub contDiff_const).div_const _))

theorem smooth : ContDiff ℝ ∞ A.turn :=
  contDiff_const.add ((cis_smooth.comp A.phase_smooth).mul (contDiff_id.sub contDiff_const))

theorem smooth_undo : ContDiff ℝ ∞ A.undo :=
  contDiff_const.add ((cis_smooth.comp A.phase_smooth.neg).mul (contDiff_id.sub contDiff_const))

theorem turn_circ (z : ℂ) : ‖A.turn z - A.c‖ = ‖z-A.c‖ := by simp [turn]
theorem undo_circ (z : ℂ) : ‖A.undo z - A.c‖ = ‖z-A.c‖ := by simp [undo]

theorem phase_turn (z : ℂ) : A.phase (A.turn z) = A.phase z := by rw [phase,turn_circ,phase]
theorem phase_undo (z : ℂ) : A.phase (A.undo z) = A.phase z := by rw [phase,undo_circ,phase]

@[simp] theorem undo_turn (z : ℂ) : A.undo (A.turn z) = z := by
  rw [undo,phase_turn,turn,add_sub_cancel_left,← mul_assoc,← cis_add,neg_add_cancel,
    cis_zero,one_mul,add_sub_cancel]

@[simp] theorem turn_undo (z : ℂ) : A.turn (A.undo z) = z := by
  rw [turn,phase_undo,undo,add_sub_cancel_left,← mul_assoc,← cis_add,add_neg_cancel,
    cis_zero,one_mul,add_sub_cancel]

def homeo : ℂ ≃ₜ ℂ :=
  ⟨⟨A.turn,A.undo,A.undo_turn,A.turn_undo⟩,A.smooth.continuous,A.smooth_undo.continuous⟩

theorem denom : 0 < A.q^2-A.p^2 := by nlinarith [A.pos,A.lt]

theorem phase_inner (hx : ‖x-A.c‖ ≤ A.p) : A.phase x = 0 := by
  rw [phase,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x-A.c)]) A.denom.le),
    mul_zero]

theorem phase_outer (hx : A.q ≤ ‖x-A.c‖) : A.phase x = 4*π := by
  rw [phase,Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ A.denom).mpr (by nlinarith [A.lt,A.pos])),mul_one]

theorem inner (hx : ‖x-A.c‖ ≤ A.p) : A.turn x = x := by
  rw [turn,A.phase_inner hx,cis_zero,one_mul,add_sub_cancel]

theorem outer (hx : A.q ≤ ‖x-A.c‖) : A.turn x = x := by
  rw [turn,A.phase_outer hx,cis_four,one_mul,add_sub_cancel]

theorem open_annulus (hx : A.turn x ≠ x) :
    A.p < ‖x-A.c‖ ∧ ‖x-A.c‖ < A.q :=
  ⟨lt_of_not_ge fun h => hx (A.inner h),lt_of_not_ge fun h => hx (A.outer h)⟩

end Ring
end Spiral
end Water
