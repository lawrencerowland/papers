import Detours.Avoid

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

abbrev Form := Plane →L[ℝ] ℝ
def unitX : Plane := (1,0)
def unitY : Plane := (0,1)
def vec (A : Form) : Plane := (A unitX, A unitY)

theorem linear_formula (A : Form) (p : Plane) : A p = p.1*A unitX + p.2*A unitY := by
  have he : p = p.1 • unitX + p.2 • unitY := by
    ext <;> simp [unitX,unitY]
  exact calc
    A p = A (p.1 • unitX + p.2 • unitY) := congrArg A he
    _ = _ := by simp

theorem nonzero {A : Form} (h : A ≠ 0) : 0 < ‖vec A‖ := by
  rw [norm_pos_iff]
  intro he
  have hx : A unitX = 0 := congrArg Prod.fst he
  have hy : A unitY = 0 := congrArg Prod.snd he
  apply h
  apply ContinuousLinearMap.ext
  intro p
  rw [linear_formula,hx,hy]
  simp

theorem square_le (A : Form) : ‖vec A‖^2 ≤ A (vec A) := by
  rw [linear_formula,vec,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only
  rcases le_total |A unitX| |A unitY| with h|h
  · rw [max_eq_right h,sq_abs];nlinarith
  rw [max_eq_left h,sq_abs];nlinarith

theorem vec_le (A : Form) : ‖vec A‖ ≤ ‖A‖ := by
  rw [vec,Prod.norm_def]
  exact max_le (by simpa [unitX,Prod.norm_def] using A.le_opNorm unitX)
    (by simpa [unitY,Prod.norm_def] using A.le_opNorm unitY)

theorem vec_sub (A B : Form) : vec A - vec B = vec (A-B) := rfl

def push (f : Plane → ℝ) (u : ℝ) (p : Plane) := p + u • vec (fderiv ℝ f p)

variable {f : Plane → ℝ} {p q : Plane} {s K u : ℝ}

theorem push_dist (hu : 0 < u) (f : Plane → ℝ) (p : Plane) :
    dist (push f u p) p = u*‖vec (fderiv ℝ f p)‖ := by
  rw [push,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hu]

theorem push_span (hu : 0 < u) (hK : slopeBound f K) (hk : 0 < K)
    (hp : p ∈ frame) (hq : q ∈ frame) :
    span (push f u p) (push f u q) ≤ (1+2*u*K)*span p q := by
  let A := vec (fderiv ℝ f p)
  let B := vec (fderiv ℝ f q)
  have h : span (p+u • A) (q+u • B) ≤ span p q + span (u • A) (u • B) := by
    apply le_trans (span_tri _ (q+u • A) _)
    simp only [span,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub,
      add_sub_add_left_eq_sub,le_refl]
  refine h.trans ?_
  have hv : ‖A-B‖ ≤ K*span p q := by
    rw [show A-B = vec (fderiv ℝ f p-fderiv ℝ f q) from vec_sub _ _]
    exact (vec_le _).trans ((hK q hq p hp).trans
      (mul_le_mul_of_nonneg_left (metric_le _ _) hk.le))
  have ht := span_le (u • A) (u • B)
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hu] at ht
  nlinarith [mul_le_mul_of_nonneg_left hv hu.le]

end Jump
end Detours
