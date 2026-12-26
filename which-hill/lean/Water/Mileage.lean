import Water.Steps

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

open Wrap Detour
open scoped NNReal

/-! The sum, Euclidean and sup metrics on the map give the same
finiteness test. Use Mathlib's partition definition in the product metric. -/

def finiteAt (f : Plane → ℝ) (s : ℝ) : Prop :=
  ∃ X Y, Walk X Y ∧ (∀ t ∈ times, s ≤ f (X t,Y t)) ∧
      BoundedVariationOn (fun t => (X t,Y t)) times

theorem compact_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Plane} (hf : ContDiff ℝ ∞ f) {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K) :
    ∃ L, LipschitzOnWith L f K := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨Real.toNNReal C,hc.lipschitzOnWith_of_nnnorm_fderiv_le
    (𝕜 := ℝ) (fun x _ => hf.differentiable (by simp) x) (fun x hx => ?_)⟩
  exact NNReal.coe_le_coe.mp ((hC x hx).trans (le_max_left _ _))

theorem lip_to_bv {X : ℝ → Plane} {L : ℝ≥0}
    (h : LipschitzOnWith L X times) : BoundedVariationOn X times := by
  have hh := h.locallyBoundedVariationOn (-1) 1 (by norm_num [times]) (by norm_num [times])
  simpa only [times,inter_self] using hh

theorem walk_to_trip {X Y : ℝ → ℝ} {a : ℝ} {f : Plane → ℝ} (hw : Walk X Y)
    (hf : ∀ t ∈ times, a ≤ f (X t,Y t)) {k : ℝ≥0}
    (hk : LipschitzOnWith k (fun t => (X t,Y t)) times) :
    ∃ d, crosses f a d := by
  let γ := fun t => (X t,Y t)
  have hi (t) (ht : t ∈ times) : γ t ∈ Detour.dry f a := ⟨walk_in hw ht,hf t ht⟩
  have he := Detour.clock (by norm_num : (-1:ℝ) ≤ 1) hi
    (show ContinuousOn (fun t : ℝ => 2*k*t) times by fun_prop) (by
      intro x hx y hy h
      have hh := hk.dist_le_mul x hx y hy
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hh
      exact (span_le _ _).trans (show 2*dist (γ x) (γ y) ≤ _ by unfold γ;linarith))
  rw [show γ (-1) = Detour.P by simp [γ,Detour.P,hw.2.2.1,hw.2.2.2.1],
    show γ 1 = Detour.Q by simp [γ,Detour.Q,hw.2.2.2.2.1,hw.2.2.2.2.2.1]] at he
  exact ⟨_,he⟩

theorem trip_finite {f : Plane → ℝ} {a d : ℝ} (h : crosses f a d) : finiteAt f a := by
  obtain ⟨X,Y,hw,hf,hv⟩ := walk_of_trip h.some
  refine ⟨X,Y,hw,hf,lip_to_bv (L := Real.toNNReal (d/2)) ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  rw [Real.dist_eq]
  exact (metric_le _ _).trans ((hv x y).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)))

theorem move_finite {f : Plane → ℝ} {a : ℝ} (W : Warp) (h : finiteAt (f ∘ W.map) a) :
    finiteAt f a := by
  obtain ⟨X,Y,hw,hf,hv⟩ := h
  have hc : Convex ℝ frame := by
    rw [← square_eq];exact (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨k,hk⟩ := compact_lip W.smooth frame_compact hc
  exact ⟨_,_,W.walk hw,hf,hk.comp_boundedVariationOn (fun _ => walk_in hw) hv⟩

theorem move_smooth {f : Plane → ℝ} {a : ℝ} (W : Warp) {X Y : ℝ → ℝ} (hw : Walk X Y)
    (hf : ∀ t ∈ times, a ≤ f (X t,Y t)) (hs : ContDiff ℝ ∞ (fun t => (X t,Y t))) :
    ∃ d, crosses (f ∘ W.map) a d := by
  have hk : ContDiff ℝ ∞ (fun t => W.map.symm (X t,Y t)) := W.backward.comp hs
  obtain ⟨k,hl⟩ := compact_lip hk (K := times) isCompact_Icc (convex_Icc _ _)
  apply walk_to_trip (W.flip.walk hw) _ hl
  intro t ht
  simpa only [Function.comp_apply,Warp.flip,Prod.mk.eta,Homeomorph.apply_symm_apply]
    using hf t ht

end Water.Thread
