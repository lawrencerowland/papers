import MountainPasses.Ridge.Saddle.Differential

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

variable {w : ℝ → ℝ} (hw : Modulus w) (hf : osgood w ≠ ⊤)

theorem cap_nn {x : ℝ} (hw : Modulus w) (hx : 0 ≤ x) : 0 ≤ capped w x :=
  (cap_zero hw).symm.le.trans (cap_mono hw hx)

theorem cap_scale {x y a : ℝ} (hw : Modulus w) (hx : 0 ≤ x) (ha : 1 ≤ a)
    (hy : y ≤ a*x) : capped w y ≤ a*capped w x := by
  refine (cap_mono hw hy).trans ?_
  rcases hx.eq_or_lt with hh|hh
  · rw [← hh,mul_zero,cap_zero hw,mul_zero]
  apply le_of_mul_le_mul_left _ hh
  exact (cap_chord hw hx (le_mul_of_one_le_left hx ha)).trans_eq (by ring)

namespace Sector
include hw hf

theorem S_origin : HasFDerivAt (S (U w)) (0 : ℂ →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun z : ℂ => 2*moll w ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa [moll_zero hw] using
      ((continuous_const (y := (2:ℝ))).mul ((moll_cont hw).comp (continuous_norm (E := ℂ)))).continuousAt
        (x := 0) |>.tendsto
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with z hz
  simp only [zero_add,show S (U w) 0 = 0 by simp [S],sub_zero,ContinuousLinearMap.zero_apply,
    Real.norm_eq_abs]
  by_cases h0 : z = 0
  · simp [h0,S]
  have hh : 2*moll w ‖z‖ < c := hz
  linarith only [S_size (U_finite hw hf) h0,(U_bounds hw (norm_pos_iff.mpr h0)).2,
    mul_le_mul_of_nonneg_right hh.le (norm_nonneg z)]

theorem S_est :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ z : ℂ, ‖fderiv ℝ (S (U w)) z‖ ≤ C*capped w ‖z‖) ∧
    ∀ z : ℂ, z ≠ 0 → ‖z‖ * ‖fderiv ℝ (fderiv ℝ (S (U w))) z‖ ≤ C*capped w ‖z‖ := by
  obtain ⟨C,hC,h⟩ := saddle_derivatives (U_finite hw hf)
  have hc : 0 ≤ C := by linarith
  refine ⟨C*exp 1,one_le_mul_of_one_le_of_one_le hC (one_le_exp (by norm_num)),?_,?_⟩
  · intro z
    by_cases hz : z = 0
    · rw [hz,(S_origin hw hf).fderiv,norm_zero,norm_zero,cap_zero hw,mul_zero]
    have hp := norm_pos_iff.mpr hz
    apply le_of_mul_le_mul_left _ hp
    exact (h z hz).1.trans ((mul_le_mul_of_nonneg_left (U_size hw hp).2 hc).trans_eq (by ring))
  intro z hz
  have hp := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq]
  exact (h z hz).2.trans ((mul_le_mul_of_nonneg_left (U_size hw hp).2 hc).trans_eq (by ring))

theorem S_C1 : ContDiff ℝ 1 (S (U w)) := by
  rw [contDiff_one_iff_fderiv,continuous_iff_continuousAt]
  constructor
  · intro z
    by_cases hz : z = 0
    · exact hz ▸ (S_origin hw hf).differentiableAt
    exact Jet.d (S_sm (U_finite hw hf) hz)
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt,(S_origin hw hf).fderiv]
    obtain ⟨C,_,h,_⟩ := S_est hw hf
    apply squeeze_zero_norm h
    simpa [cap_zero hw] using
      ((continuous_const (y := C)).mul ((cap_cont hw).comp (continuous_norm (E := ℂ)))).continuousAt
        (x := 0) |>.tendsto
  exact (Jet.dsm (S_sm (U_finite hw hf) hz)).continuousAt

theorem S_modulus : ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : ℂ,
    ‖fderiv ℝ (S (U w)) x - fderiv ℝ (S (U w)) y‖ ≤ C*capped w (dist x y) := by
  obtain ⟨C,hC,h,h'⟩ := S_est hw hf
  have hc : 0 ≤ C := by linarith
  refine ⟨5*C,by linarith,fun x y => ?_⟩
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  by_cases he : x = y
  · simp [he,cap_zero hw]
  by_cases hl : ‖x‖ ≤ 2*d
  · have hu : ‖y‖ ≤ 3*d := by
      have hi := norm_le_norm_add_norm_sub x y
      rw [← dist_eq_norm] at hi
      change ‖y‖ ≤ ‖x‖ + d at hi
      linarith
    refine (norm_sub_le _ _).trans ((add_le_add (h x) (h y)).trans ?_)
    exact (add_le_add (mul_le_mul_of_nonneg_left (cap_scale hw hd (by norm_num) hl) hc)
      (mul_le_mul_of_nonneg_left (cap_scale hw hd (by norm_num) hu) hc)).trans_eq (by dsimp [d];ring)
  have hp : 0 < d := dist_pos.mpr he
  have hs (z : ℂ) (hz : z ∈ closedBall x d) : d ≤ ‖z‖ := by
    have hi := norm_le_norm_add_norm_sub z x
    rw [← dist_eq_norm] at hi
    linarith [mem_closedBall.mp hz]
  have hn (z) (hz : z ∈ closedBall x d) := norm_pos_iff.mp (hp.trans_le (hs z hz))
  have hi (z) (hz : z ∈ closedBall x d) :
      ‖fderiv ℝ (fderiv ℝ (S (U w))) z‖ ≤ C*capped w d / d := by
    rw [le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ (hp.trans_le (hs z hz))
    linarith only [mul_le_mul_of_nonneg_left (h' z (hn z hz)) hp.le,
      mul_le_mul_of_nonneg_left (cap_chord hw hd (hs z hz)) hc]
  have hb := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => Jet.d (Jet.dsm (S_sm (U_finite hw hf) (hn z hz)))) hi
    (show y ∈ closedBall x d by rw [mem_closedBall,dist_comm])
    (mem_closedBall_self hd)
  rw [show ‖x-y‖ = d from (dist_eq_norm _ _).symm,div_mul_cancel₀ _ hp.ne'] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (cap_nn hw hd))

end Sector
end MountainPasses.Ridge
