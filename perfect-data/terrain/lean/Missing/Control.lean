import Paired.Conventions

/-! A radius and derivative estimates valid for *every* terrain with the
same Hessian bound and pass in a fixed interior height range. -/

noncomputable section
open Filter MeasureTheory Set Topology Metric MountainPasses
open scoped ContDiff Real ENNReal
namespace Missing
open Paired Paired.Sard

variable {f : Plane → ℝ} {s m K R : ℝ} {z w x : ℂ}

def bounded (f : Plane → ℝ) (K : ℝ) : Prop :=
  ∀ p ∈ Sard.inner, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ K

private theorem slopes (h : Admissible f) (hb : bounded f K)
    {p q : Plane} (hp : p ∈ Sard.inner) (hq : q ∈ Sard.inner) :
    ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ K * ‖p - q‖ := by
  have hc : Convex ℝ Sard.inner := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => hd.differentiable (by simp) t) hb hq hp

private theorem height_bound (h : Admissible f) (hb : bounded f K) (hK : 0 < K)
    {p q : Plane} (hp : p ∈ Sard.inner) (hq : q ∈ Sard.inner) :
    ‖f p - f q‖ ≤ (K*4) * ‖p - q‖ := by
  have hc : Convex ℝ Sard.inner := (convex_Ioo _ _).prod (convex_Ioo _ _)
  apply hc.norm_image_sub_le_of_norm_fderiv_le (fun t _ => h.smooth.differentiable (by simp) t)
    _ hq hp
  intro t ht
  have hl : ((-1:ℝ),(-1:ℝ)) ∈ Sard.inner := by norm_num [Sard.inner]
  have hz := ((h.maxima _ (inner_sub hl)).mpr (Or.inl rfl)).isLocalMax
    (mem_of_superset (inner_open.mem_nhds hl) inner_sub)
  have hs := slopes h hb ht hl
  rw [hz.fderiv_eq_zero, sub_zero] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (by linarith [frame_norm (inner_sub ht),frame_norm (inner_sub hl)])) hK.le)

private def stretch : ℂ →L[ℝ] Plane :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp ((4:ℝ) • ContinuousLinearMap.id ℝ ℂ)

private theorem high_point (h : Admissible f) (hs : 0 < s)
    (hz : s/2 ≤ lifted s f z) :
    growSq z ∈ Sard.inner ∧ lifted s f z = f (growSq z) := by
  obtain ⟨hz',hh⟩ := lifted_above h ((half_pos hs).trans_le hz)
  refine ⟨?_,trim_high hs hz' (hz.trans hh)⟩
  exact by_contra fun hn => ((half_pos hs).trans_le (hz.trans hh)).ne' (h.rim _ hz' hn)

def scaleRate (K : ℝ) : ℝ := K * ‖stretch‖ * ‖stretch‖ + 1

theorem scaleRate_pos (hK : 0 < K) : 0 < scaleRate K := by unfold scaleRate; positivity

private theorem stretch_diff (z w : ℂ) :
    ‖growSq z - growSq w‖ ≤ ‖stretch‖ * dist z w := by
  change ‖stretch z - stretch w‖ ≤ _
  rw [← map_sub,dist_eq_norm]
  exact stretch.le_opNorm _

private theorem high_slope (h : Admissible f) (hs : 0 < s)
    (hz : s/2 < lifted s f z) :
    fderiv ℝ (lifted s f) z = (fderiv ℝ f (growSq z)).comp stretch := by
  have he : lifted s f =ᶠ[𝓝 z] f ∘ stretch := by
    filter_upwards [((lifted_smooth h hs).continuous.continuousAt (lt_mem_nhds hz))]
      with q hq using (high_point h hs (le_of_lt hq)).2
  rw [he.fderiv_eq,fderiv_comp _ (h.smooth.differentiable (by simp) _)
    stretch.differentiableAt,stretch.hasFDerivAt.fderiv]
  rfl

theorem lifted_slopes (h : Admissible f) (hb : bounded f K) (hK : 0 < K)
    (hs : 0 < s) (hz : s/2 < lifted s f z) (hw : s/2 < lifted s f w) :
    ‖fderiv ℝ (lifted s f) z - fderiv ℝ (lifted s f) w‖ ≤ scaleRate K * dist z w := by
  rw [high_slope h hs hz,high_slope h hs hw,← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have ht := (slopes h hb (high_point h hs hz.le).1 (high_point h hs hw.le).1).trans
    (mul_le_mul_of_nonneg_left (stretch_diff z w) hK.le)
  refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
  unfold scaleRate
  nlinarith only [dist_nonneg (x := z) (y := w)]

/-- The radius works independently of the terrain for a pass at least
2d above the boundary and d below the summit height. -/
theorem high_radius {d : ℝ} (hd : 0 < d) (hK : 0 < K) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ (f : Plane → ℝ), Admissible f → bounded f K →
      ∀ s : ℝ, 2*d ≤ s → s ≤ 800-d → ∀ x : ℂ, lifted s f x = s →
      ∀ z ∈ ball x R, s/2 < lifted s f z ∧ lifted s f z < 800 := by
  let A := K*4*‖stretch‖ + 1
  have hA : 0 < A := by unfold A; positivity
  let ρ := min 1 (d/A)
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hρ,min_le_left _ _,?_⟩
  intro g h hb u hu hv x hx z hz
  have hpos : 0 < u := by linarith
  have h₀ := high_point h hpos (show u/2 ≤ lifted u g x by linarith)
  have local_bound (w : ℂ) (hw : w ∈ ball x ρ) (he : u/2 ≤ lifted u g w) :
      u/2 < lifted u g w ∧ lifted u g w < 800 := by
    obtain ⟨hi,eq⟩ := high_point h hpos he
    have hh := (height_bound h hb hK hi h₀.1).trans
      (mul_le_mul_of_nonneg_left (stretch_diff w x) (by positivity))
    rw [← eq,← h₀.2,hx,Real.norm_eq_abs] at hh
    have hw' := (lt_div_iff₀ hA).mp ((mem_ball.mp hw).trans_le
      (show ρ ≤ d/A from min_le_right _ _))
    unfold A at hw'
    have ht := abs_lt.mp (show |lifted u g w - u| < d from hh.trans_lt
      (by nlinarith only [hw',dist_nonneg (x := w) (y := x)]))
    constructor <;> linarith [ht.1,ht.2]
  by_cases hh : u/2 ≤ lifted u g z
  · exact local_bound z hz hh
  obtain ⟨w,hw,he⟩ := (convex_ball x ρ).isPreconnected.intermediate_value hz
    (mem_ball_self hρ) (lifted_smooth h hpos).continuous.continuousOn
    (show u/2 ∈ Icc (lifted u g z) (lifted u g x) from ⟨(not_le.mp hh).le, by linarith⟩)
  exact False.elim ((local_bound w hw (ge_of_eq he)).1.ne he.symm)

end Missing
