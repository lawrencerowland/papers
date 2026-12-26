import Detours.Vector

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {p q : Plane} {s K u : ℝ}

theorem first_order (hf : Admissible f) (hk : 0 < K) (hK : slopeBound f K)
    (hp : p ∈ frame) (hq : q ∈ frame) :
    |f q - f p - fderiv ℝ f p (q-p)| ≤ K*dist q p*dist q p := by
  rw [← Real.norm_eq_abs,dist_eq_norm]
  have hv : Convex ℝ (frame ∩ closedBall p (dist q p)) :=
    frame_convex.inter (convex_closedBall _ _)
  apply hv.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.smooth.differentiable (by norm_num) z) _
      ⟨hp,mem_closedBall_self dist_nonneg⟩ ⟨hq,mem_closedBall.mpr le_rfl⟩
  intro z hz
  exact (hK p hp _ hz.1).trans (mul_le_mul_of_nonneg_left
    ((mem_closedBall.mp hz.2).trans_eq (dist_eq_norm _ _)) hk.le)

theorem move (hf : Admissible f) (hk : 0 < K) (hK : slopeBound f K)
    (hu : 0 < u) (hm : K*u < 1)
    (hp : p ∈ allow f s (critical f s)) (hq : push f u p ∈ frame) :
    s < f (push f u p) := by
  have ht := first_order hf hk hK hp.1.1 hq
  rw [push_dist hu,show push f u p-p = u • vec (fderiv ℝ f p) by
    rw [push,add_sub_cancel_left],map_smul,smul_eq_mul,abs_le] at ht
  let A := fderiv ℝ f p
  have he : f p + (1-K*u)*u*‖vec A‖^2 ≤ f (push f u p) := by
    have hl := mul_le_mul_of_nonneg_left (square_le A) hu.le
    dsimp [A] at hl ⊢
    nlinarith [ht.1]
  apply lt_of_lt_of_le _ he
  rcases hp.1.2.eq_or_lt with hv|hv
  · have hn : A ≠ 0 := fun ha => hp.2 ⟨hp.1.1,hv.symm,ha⟩
    rw [hv]
    exact lt_add_of_pos_right _ (mul_pos
      (mul_pos (sub_pos.mpr hm) hu) (pow_pos (nonzero hn) 2))
  exact hv.trans_le (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hu.le) (sq_nonneg _)))

theorem fix_max (hf : Admissible f) (hu : p = P ∨ p = Q) (u : ℝ) : push f u p = p := by
  have hp : p ∈ Sard.inner := by
    rcases hu with rfl|rfl <;> norm_num [Sard.inner,P,Q]
  have ha := (hf.maxima p (inner_sub hp)).mpr hu
  have ht : IsLocalMax f p :=
    ha.isLocalMax (mem_of_superset (inner_open.mem_nhds hp) inner_sub)
  simp [push,ht.fderiv_eq_zero,vec]

theorem push_cont (hf : Admissible f) (u : ℝ) : Continuous (push f u) := by
  have hd := hf.smooth.continuous_fderiv (by norm_num)
  unfold push vec
  fun_prop

theorem room (hf : Admissible f) (hs : 0 < s) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ p ∈ Water.Detour.dry f s, push f u p ∈ frame := by
  have hc : IsCompact (Water.Detour.dry f s) :=
    frame_compact.inter_right (isClosed_le continuous_const hf.smooth.continuous)
  have hi : Water.Detour.dry f s ⊆ Sard.inner := by
    intro p hp
    by_contra h
    have := hp.2
    rw [hf.rim p hp.1 h] at this
    exact hs.not_ge this
  obtain ⟨b,hb,hb'⟩ := hc.exists_thickening_subset_open inner_open hi
  obtain ⟨M,hM⟩ := frame_compact.exists_bound_of_continuousOn
    (hf.smooth.continuous_fderiv (by norm_num)).continuousOn
  have ht : Tendsto (fun u : ℝ => u*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const M
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hb)] with u hu he
  intro p hp
  have hu' : 0 < u := hu
  apply inner_sub
  apply hb'
  apply mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [push_dist hu']
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((vec_le _).trans (hM p hp.1)) hu'.le) he

end Jump
end Detours
