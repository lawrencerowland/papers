import Water.Local

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

/-! Passing the uniform bound through the two fixed outer rotations. -/

def move (θ : ℝ) := (rotateDisk outer (-(4*π)) outer_fits).thenMap
    (rotateDisk middle θ middle_fits)

theorem plain_eq (B : Board) (k : Bool) :
    (Grade.plain B).mountain k = raw B k ∘ (move B.θ).map := by
  funext p
  obtain ⟨z,rfl⟩ := xy.surjective p
  change B.land k (B.transform.map (xy z)) = B.land k
    (xy (spin B.pivot (π/2) (xy.symm ((rotateDisk middle B.θ middle_fits).map
      ((rotateDisk outer (-(4*π)) outer_fits).map (xy z))))))
  rw [B.transform_apply,rotate_apply,rotate_apply,spin_turn,ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem raw_smooth (B : Board) (k : Bool) : ContDiff ℝ ∞ (raw B k) :=
  (B.land_smooth k).comp (xy.contDiff.comp
    ((spin_smooth B.pivot (π/2)).comp xy.symm.contDiff))

theorem raw_bounds :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ (B : Board) (k : Bool),
      (∀ p ∈ frame, ‖fderiv ℝ (raw B k) p‖ ≤ A) ∧ Scan.Slope D (raw B k) := by
  obtain ⟨A,hA,ha⟩ := uniform_raw (show (1:ℕ) ≤ 2 by decide)
  obtain ⟨D,hD,hd⟩ := uniform_raw (le_refl 2)
  refine ⟨A,D,hA,hD,fun B k => ⟨?_,?_⟩⟩
  · intro p hp
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),norm_iteratedFDeriv_fderiv]
    exact ha B k p hp
  have hB : ContDiff ℝ ∞ (fderiv ℝ (raw B k)) := (raw_smooth B k).fderiv_right (by simp)
  intro x hx y hy
  rw [dist_eq_norm]
  apply frame_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hB.differentiable (by simp) p) _ hy hx
  intro p hp
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_fderiv]
  exact hd B k p hp

theorem warp_limits (W : Warp) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
      (∀ p ∈ frame, ‖fderiv ℝ W.map p‖ ≤ M) ∧
      (∀ x ∈ frame, ∀ y ∈ frame, dist (W.map x) (W.map y) ≤ M * dist x y) ∧
      ∀ x ∈ frame, ∀ y ∈ frame,
        ‖fderiv ℝ W.map x-fderiv ℝ W.map y‖ ≤ N * dist x y := by
  have h : ContDiff ℝ ∞ (fderiv ℝ W.map) := W.smooth.fderiv_right (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ W.map)) := h.fderiv_right (by simp)
  obtain ⟨M,hM⟩ := frame_compact.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨N,hN⟩ := frame_compact.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ W.map)) hd.continuous.continuousOn
  have hp : ((0,0):Plane) ∈ frame := by norm_num [frame,Prod.le_def]
  refine ⟨M,N,(norm_nonneg _).trans (hM _ hp),(norm_nonneg _).trans (hN _ hp),hM,?_,?_⟩
  · intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact frame_convex.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => W.smooth.differentiable (by simp) p) hM hy hx
  intro x hx y hy
  rw [dist_eq_norm]
  exact frame_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => h.differentiable (by simp) p) hN hy hx

theorem uniform_slope (θ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (B : Board), B.θ = θ → ∀ k, Scan.Slope L ((Grade.plain B).mountain k) := by
  obtain ⟨A,D,hA,hD,h⟩ := raw_bounds
  let W := move θ
  obtain ⟨M,N,hM,hN,hw,hl,hd⟩ := warp_limits W
  refine ⟨D*M^2+A*N+1,by positivity,?_⟩
  intro B hθ k
  rw [plain_eq,hθ]
  intro x hx y hy
  have hf := (raw_smooth B k).differentiable (by simp)
  have hg := W.smooth.differentiable (by simp)
  rw [fderiv_comp x (hf _) (hg _),fderiv_comp y (hf _) (hg _)]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _
    ((fderiv ℝ (raw B k) (W.map y)).comp (fderiv ℝ W.map x)) _)
  rw [← ContinuousLinearMap.sub_comp,← ContinuousLinearMap.comp_sub]
  have hv := (h B k).2 _ (W.into hx) _ (W.into hy)
  have ha := (h B k).1 _ (W.into hy)
  apply le_trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (hv.trans (mul_le_mul_of_nonneg_left (hl _ hx _ hy) hD)) (hw _ hx) (norm_nonneg _)
        (by positivity)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ha (hd _ hx _ hy) (norm_nonneg _) hA)))
  linarith [dist_nonneg (x := x) (y := y)]

end Water.Precision
