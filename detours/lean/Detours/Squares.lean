import Detours.Classify
import MountainPasses.Density

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {s K r : ℝ} {p q : Plane}

def critical (f : Plane → ℝ) (s : ℝ) :=
  {p ∈ frame | f p = s ∧ fderiv ℝ f p = 0}

def slopeBound (f : Plane → ℝ) (K : ℝ) :=
  ∀ x ∈ frame, ∀ y ∈ frame, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * dist y x

theorem slope (hf : Admissible f) : ∃ K > 0, slopeBound f K := by
  have ht : ContDiff ℝ 1 (fderiv ℝ f) := hf.smooth.fderiv_right (by
    exact WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) + 1 ≤ ⊤))
  obtain ⟨k,hk⟩ := frame_compact.exists_bound_of_continuousOn
    (ht.continuous_fderiv le_rfl).continuousOn
  refine ⟨max k 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x hx y hy
  rw [dist_eq_norm]
  exact frame_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ht.differentiable le_rfl z) (fun z hz => (hk z hz).trans (le_max_left _ _)) hx hy

theorem growth (hf : Admissible f) (hk : 0 < K) (hK : slopeBound f K)
    (hc : p ∈ critical f s) (hx : q ∈ frame) {x : Plane} (hy : x ∈ frame)
    (hr : dist q p ≤ r) (hu : dist x p ≤ r) :
    |f x-f q| ≤ K*r*dist x q := by
  rw [← Real.norm_eq_abs,dist_eq_norm x q]
  have h : Convex ℝ (frame ∩ closedBall p r) := frame_convex.inter (convex_closedBall _ _)
  apply h.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.smooth.differentiable (by norm_num) z) _ ⟨hx,hr⟩ ⟨hy,hu⟩
  intro z hz
  have hd := hK p hc.1 z hz.1
  rw [hc.2.2,sub_zero] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hz.2 hk.le)

theorem square_area (p : Plane) (hr : 0 < r) :
    volume.real (ball p r) = 4*r^2 := by
  have he : ball p r = ball p.1 r ×ˢ ball p.2 r := by
    ext q
    simp [mem_ball,Prod.dist_eq]
  rw [measureReal_def,he,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_ball, Real.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem ground_area (hf : Admissible f) (s r : ℝ) :
    (law f).real (ball s r) = volume.real (f ⁻¹' ball s r ∩ frame) := by
  rw [measureReal_def,measureReal_def,law,
    Measure.map_apply hf.smooth.continuous.measurable measurableSet_ball,
    ground,Measure.restrict_apply (hf.smooth.continuous.measurable measurableSet_ball),square_eq]

theorem internal (hf : Admissible f) (hs : 0 < s) (hp : p ∈ critical f s) :
    p ∈ Sard.inner := by
  by_contra h
  exact hs.ne (by rw [← hp.2.1, hf.rim p hp.1 h])

end Jump
end Detours
