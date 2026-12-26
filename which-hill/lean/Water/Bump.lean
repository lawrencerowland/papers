import Water.Adversary
import MountainPasses.Radial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses
open scoped ContDiff
open Probe
namespace Hills

/-! Uniform control of a shrinking smooth perturbation with an arbitrary
normalized modulus for its Hessian. -/

def cap : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
def dilation (r : ℝ) := r⁻¹ • ContinuousLinearMap.id ℝ ℂ
def bump (r d : ℝ) : ℂ → ℝ := d • ((cap : ℂ → ℝ) ∘ dilation r)
abbrev H2 (u : ℂ → ℝ) := iteratedFDeriv ℝ 2 u

variable {r d C : ℝ} {x : ℂ} {σ : ℝ → ℝ}

theorem cap_smooth : ContDiff ℝ ∞ (cap : ℂ → ℝ) := cap.contDiff

theorem dilation_norm (hr : 0 < r) (x : ℂ) : ‖dilation r x‖ = ‖x‖/r := by
  change ‖r⁻¹ • x‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]

theorem dilation_bound (hr : 0 < r) : ‖dilation r‖ = r⁻¹ := by
  rw [dilation,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ContinuousLinearMap.norm_id,mul_one]

theorem bump_smooth (r d : ℝ) : ContDiff ℝ ∞ (bump r d) :=
  contDiff_const.smul (cap_smooth.comp (dilation r).contDiff)

theorem bump_small (hr : 0 < r) (hx : ‖x‖ ≤ r/2) : bump r d x = d := by
  have hm : dilation r x ∈ closedBall (0:ℂ) cap.rIn := by
    rw [mem_closedBall,dist_zero_right,dilation_norm hr]
    change ‖x‖/r ≤ 1/2
    exact (div_le_iff₀ hr).mpr (by linarith)
  simp [bump,cap.one_of_mem_closedBall hm]

theorem bump_large (hr : 0 < r) (hx : r ≤ ‖x‖) : bump r d x = 0 := by
  have hm : cap.rOut ≤ dist (dilation r x) 0 := by
    rw [dist_zero_right,dilation_norm hr]
    exact (one_le_div hr).mpr hx
  simp [bump,cap.zero_of_le_dist hm]

theorem cap_bound (i : ℕ) : ∃ A : ℝ, ∀ x : ℂ,
    ‖iteratedFDeriv ℝ i (cap : ℂ → ℝ) x‖ ≤ A :=
  (cap.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
    (cap_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top))

structure CapCost (C : ℝ) : Prop where
  one : 1 ≤ C
  two : ∀ x : ℂ, ‖H2 (cap : ℂ → ℝ) x‖ ≤ C
  three : ∀ x : ℂ, ‖iteratedFDeriv ℝ 3 (cap : ℂ → ℝ) x‖ ≤ C

theorem cost_exists : ∃ C : ℝ, CapCost C := by
  obtain ⟨A,hA⟩ := cap_bound 2
  obtain ⟨B,hB⟩ := cap_bound 3
  exact ⟨max 1 (max A B),le_max_left _ _,
    fun x => (hA x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x => (hB x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem bump_jet (hr : 0 < r) (i : ℕ) (d : ℝ)
    (hcap : ∀ x : ℂ, ‖iteratedFDeriv ℝ i (cap : ℂ → ℝ) x‖ ≤ C) (x : ℂ) :
    ‖iteratedFDeriv ℝ i (bump r d) x‖ ≤ |d| * (C * (r⁻¹)^i) := by
  have hc : ContDiff ℝ i (cap : ℂ → ℝ) := cap.contDiff
  rw [bump,iteratedFDeriv_const_smul_apply (hc.comp (dilation r).contDiff).contDiffAt,
    norm_smul,Real.norm_eq_abs,(dilation r).iteratedFDeriv_comp_right hc x le_rfl]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,dilation_bound hr]
  exact mul_le_mul_of_nonneg_right (hcap _) (by positivity)

theorem hessian (hC : CapCost C) (hr : 0 < r)
    (hd : 16* |d| *C ≤ r^2 * σ r) (x : ℂ) :
    ‖H2 (bump r d) x‖ ≤ σ r/16 := by
  apply (bump_jet hr 2 d hC.two x).trans
  field_simp
  linarith

theorem third (hC : CapCost C) (hr : 0 < r)
    (hd : 16* |d| *C ≤ r^2 * σ r) (x : ℂ) :
    ‖fderiv ℝ (H2 (bump r d)) x‖ ≤ σ r/(16*r) := by
  rw [H2,norm_fderiv_iteratedFDeriv]
  apply (bump_jet hr 3 d hC.three x).trans
  field_simp
  linarith

theorem bump_modulus (hw : Modulus σ) (hC : CapCost C) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : 16* |d| *C ≤ r^2 * σ r) (x y : ℂ) (hdist : dist x y ≤ 1) :
    ‖H2 (bump r d) x - H2 (bump r d) y‖ ≤ σ (dist x y) := by
  have hp := hw.pos hr hr'
  rcases le_total r (dist x y) with hl|hl
  · apply (norm_sub_le _ _).trans
    have hle := hw.mono ⟨hr.le,hr'⟩ ⟨dist_nonneg,hdist⟩ hl
    linarith [hessian hC hr hd x,hessian hC hr hd y]
  have hc : Differentiable ℝ (H2 (bump r d)) :=
    (bump_smooth r d).differentiable_iteratedFDeriv (by norm_cast)
  apply ((convex_univ : Convex ℝ (univ : Set ℂ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hc z) (fun z _ => third hC hr hd z) (mem_univ y) (mem_univ x)).trans
  rw [← dist_eq_norm,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  have hm := hw.chord dist_nonneg hl hr'
  linarith [mul_nonneg (dist_nonneg (x := x) (y := y)) hp.le]

theorem jet_locally_const {u : ℂ → ℝ} (h : u =ᶠ[𝓝 x] fun _ => d)
    (i : ℕ) (hi : i ≠ 0) : iteratedFDeriv ℝ i u x = 0 := by
  rw [(h.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_const_of_ne hi]
  rfl

theorem bump_jet_zero (hr : 0 < r) (hx : r < ‖x‖) (d : ℝ) :
    H2 (bump r d) x = 0 := by
  apply jet_locally_const (d := 0) _ _ (by norm_num)
  filter_upwards [(continuous_norm.continuousAt (x := x)).preimage_mem_nhds
    (Ioi_mem_nhds hx)] with y hy
  exact bump_large hr (le_of_lt hy)

end Hills
end Water
