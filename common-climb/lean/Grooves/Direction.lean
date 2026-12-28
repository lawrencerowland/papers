import Grooves.Realise
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

variable {p q u : Plane} {a b c r x y : ℝ}

theorem rho_smoothAt (hp : 0 < rho p) : ContDiffAt ℝ ∞ rho p := by
  unfold rho
  apply ContDiffAt.sqrt (by fun_prop)
  change p.1^2+p.2^2 ≠ 0
  rw [← rho_sq]
  positivity

def direction (p : Plane) : Plane := (rho p)⁻¹ • p

theorem dir_smoothAt (hp : 0 < rho p) : ContDiffAt ℝ ∞ direction p :=
  ((rho_smoothAt hp).inv hp.ne').smul contDiffAt_id

theorem dir_unit (hp : 0 < rho p) : rho (direction p) = 1 := by
  rw [direction,rho_scale _ (by positivity),inv_mul_cancel₀ hp.ne']

theorem dir_restore (hp : 0 < rho p) : rho p • direction p = p := by
  rw [direction,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

theorem dir_scaled (hu : rho u = 1) (hr : 0 < r) : direction (r • u) = u := by
  rw [direction,rho_scale _ hr.le,hu,mul_one,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem dir_reflect (p : Plane) : direction (reflect p) = reflect (direction p) := by
  rw [direction,direction,rho_reflect]
  ext <;> simp [reflect]

def unitBox := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

theorem in_unitBox (hu : rho u = 1) : u ∈ unitBox :=
  ⟨abs_le.mp ((rho_x u).trans_eq hu),abs_le.mp ((rho_y u).trans_eq hu)⟩

theorem smooth_bound {f : Plane → ℝ} (hf : ∀ u ∈ unitBox, ContDiffAt ℝ ∞ f u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ unitBox, ∀ v ∈ unitBox, |f u-f v| ≤ A*dist u v := by
  have h : ContinuousOn (fderiv ℝ f) unitBox := fun u hu =>
    ((hf u hu).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  have h0 : (0:Plane) ∈ unitBox := by constructor <;> norm_num
  refine ⟨A,(norm_nonneg _).trans (hA 0 h0),?_⟩
  intro u hu v hv
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hf w hw).differentiableAt (by simp)) hA
    ((convex_Icc _ _).prod (convex_Icc _ _)) hv hu

theorem direction_diff (h : 0 < a) (hp : a ≤ rho p)
    (hd : |rho p*x-rho q*y| ≤ euclidean.step p q) (hy : |y| ≤ 1) :
    |x-y| ≤ 2/a*euclidean.step p q := by
  have he := abs_add_le (rho p*x-rho q*y) ((rho q-rho p)*y)
  rw [show rho p*x-rho q*y+(rho q-rho p)*y=rho p*(x-y) by ring,abs_mul,abs_mul,
    abs_of_pos (h.trans_le hp),abs_sub_comm (rho q)] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  have hh := mul_le_of_le_one_right (abs_nonneg (rho p-rho q)) hy
  linarith [rho_lip p q,mul_le_mul_of_nonneg_right hp (abs_nonneg (x-y))]

theorem dir_lip (h : 0 < a) (hp : a ≤ rho p) (hq : a ≤ rho q) :
    dist (direction p) (direction q) ≤ 2/a*euclidean.step p q := by
  have he := dir_restore (h.trans_le hp)
  have hf := dir_restore (h.trans_le hq)
  have hz := dir_unit (h.trans_le hq)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · apply direction_diff (q:=q) h hp _ ((rho_x _).trans_eq hz)
    change |(rho p • direction p).1-(rho q • direction q).1| ≤ _
    rw [he,hf]
    exact euclidean.horiz _ _
  apply direction_diff (q:=q) h hp _ ((rho_y _).trans_eq hz)
  change |(rho p • direction p).2-(rho q • direction q).2| ≤ _
  rw [he,hf]
  exact euclidean.vert _ _

end Sharp
end Grooves
