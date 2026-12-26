import Detours.Closure

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

/-- One bound controls slopes, their variation and room near the waterline. -/
structure Control (f : Plane → ℝ) (K : ℝ) : Prop where
  hill : Admissible f
  big : 1 ≤ K
  variation : slopeBound f K
  slope : ∀ p ∈ frame, ‖fderiv ℝ f p‖ ≤ K
  margin : ∀ p ∈ Water.Detour.dry f 200, ∀ q : Plane, K*dist q p < 1 → q ∈ frame

variable {K J s u : ℝ} {p q : Plane} {f : Plane → ℝ}

theorem Control.pos (H : Control f K) : 0 < K := zero_lt_one.trans_le H.big

theorem Control.higher (H : Control f K) (h : K ≤ J) : Control f J := by
  refine ⟨H.hill,H.big.trans h,fun p hp q hq => ?_,fun p hp => (H.slope p hp).trans h,?_⟩
  · exact (H.variation p hp q hq).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  exact fun p hp q hq => H.margin p hp q ((mul_le_mul_of_nonneg_right h dist_nonneg).trans_lt hq)

theorem controlled (hf : Admissible f) : ∃ K, Control f K := by
  have hc : IsCompact (Water.Detour.dry f 200) :=
    frame_compact.inter_right (isClosed_le continuous_const hf.smooth.continuous)
  have hi : Water.Detour.dry f 200 ⊆ Sard.inner := by
    intro p hp
    by_contra h
    have := hp.2
    rw [hf.rim p hp.1 h] at this
    norm_num at this
  obtain ⟨b,hb,hb'⟩ := hc.exists_thickening_subset_open inner_open hi
  obtain ⟨M,hM⟩ := frame_compact.exists_bound_of_continuousOn
    (hf.smooth.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨k,_,hk⟩ := slope hf
  let K := max (max k M) (max 1 (1/b))
  have hk' : k ≤ K := le_trans (le_max_left ..) (le_max_left ..)
  have hM' : M ≤ K := le_trans (le_max_right ..) (le_max_left ..)
  have hb'' : 1/b ≤ K := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨K,hf,le_trans (le_max_left ..) (le_max_right ..),fun p hp q hq => ?_,
    fun p hp => (hM p hp).trans hM',?_⟩
  · exact (hk p hp q hq).trans (mul_le_mul_of_nonneg_right hk' dist_nonneg)
  intro p hp q hq
  apply inner_sub
  apply hb'
  apply mem_thickening_iff.mpr
  have hd := (mul_le_mul_of_nonneg_right hb'' dist_nonneg).trans_lt hq
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hb, one_mul] at hd
  exact ⟨p,hp,hd⟩

theorem Control.lip (H : Control f K) (hp : p ∈ frame) (hq : q ∈ frame) :
    |f p-f q| ≤ K*dist p q := by
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact frame_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => H.hill.smooth.differentiable (by norm_num) z) H.slope hq hp

theorem norm_bound (A : Form) : ‖A‖ ≤ 2*‖vec A‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro p
  rw [Real.norm_eq_abs,linear_formula]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_mul]
  have h₁ : |p.1| ≤ ‖p‖ := by simp [Prod.norm_def]
  have h₂ : |p.2| ≤ ‖p‖ := by simp [Prod.norm_def]
  have h₃ : |A unitX| ≤ ‖vec A‖ := by simp [vec,Prod.norm_def]
  have h₄ : |A unitY| ≤ ‖vec A‖ := by simp [vec,Prod.norm_def]
  nlinarith [mul_le_mul h₁ h₃ (abs_nonneg _) (norm_nonneg _),
    mul_le_mul h₂ h₄ (abs_nonneg _) (norm_nonneg _)]

def bad (f : Plane → ℝ) (s u : ℝ) :=
  {p ∈ Water.Detour.dry f s | f p ≤ s+u^2 ∧ ‖vec (fderiv ℝ f p)‖ ≤ u}

theorem Control.growth (H : Control f K) (hu : 0 < u) (i : ℕ)
    (hp : p ∈ bad f s u) (hq : q ∈ frame) {x : Plane} (hx : x ∈ frame)
    (hr : dist q p ≤ 2*(a i*u)) (ht : dist x p ≤ 2*(a i*u)) :
    |f x-f q| ≤ (4*K*(a i*u))*dist x q := by
  rw [← Real.norm_eq_abs,dist_eq_norm x q]
  have h : Convex ℝ (frame ∩ closedBall p (2*(a i*u))) :=
    frame_convex.inter (convex_closedBall _ _)
  apply h.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => H.hill.smooth.differentiable (by norm_num) z) _ ⟨hq,hr⟩ ⟨hx,ht⟩
  intro z hz
  have hd := (H.variation _ hp.1.1 z hz.1).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2) H.pos.le)
  have he : ‖fderiv ℝ f p‖ ≤ 2*u :=
    (norm_bound _).trans (mul_le_mul_of_nonneg_left hp.2.2 (by norm_num))
  have h₀ := mul_le_mul_of_nonneg_right (one_a i) hu.le
  have h₁ := mul_le_mul_of_nonneg_right H.big (mul_pos (pos_a i) hu).le
  linarith [norm_le_norm_sub_add (fderiv ℝ f z) (fderiv ℝ f p)]

end Jump
end Detours
