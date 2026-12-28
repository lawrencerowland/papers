import Certificate.Coil
import Water.Mileage

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


theorem step_dist (N : Ruler) (p q : Plane) : dist p q ≤ N.step p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (N.horiz _ _) (N.vert _ _)

theorem finite_transfer (W : Warp) {f : Plane → ℝ} (h : fitsR N f d b) :
    ∃ e, fitsR N (f ∘ W.map) e b := by
  obtain ⟨L,hL⟩ := Water.Thread.compact_lip W.backward frame_compact frame_convex
  let r : ℝ := 2*L+1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨T,ht⟩ := h
  let U : Climb.Map.Journey N P Q (r*d) := {
    go := fun t => W.map.symm (T.go (t/r))
    nonneg := mul_nonneg hr.le T.nonneg
    start := by rw [zero_div,T.start];exact W.flip.left
    stop := by rw [mul_div_cancel_left₀ _ hr.ne',T.stop];exact W.flip.right
    inside := fun t => W.flip.into (T.inside _)
    speed := by
      intro s t hst
      have hu := div_le_div_of_nonneg_right hst hr.le
      have hd := (step_dist N _ _).trans (T.speed _ _ hu)
      have hv := (hL.dist_le_mul _ (T.inside (s/r)) _ (T.inside (t/r))).trans
        (mul_le_mul_of_nonneg_left hd (by positivity))
      have hb : 2*(L:ℝ)*(t/r-s/r) ≤ t-s := by
        calc
          _ ≤ r*(t/r-s/r) := mul_le_mul_of_nonneg_right
            (by unfold r;linarith) (sub_nonneg.mpr hu)
          _ = _ := by rw [← sub_div,mul_div_cancel₀ _ hr.ne']
      apply (N.step_le _ _).trans
      apply (span_le _ _).trans
      exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans
        (by rwa [← mul_assoc]) }
  have m : MapsTo (fun t : ℝ => t/r) (Icc 0 (r*d)) (Icc 0 d) := by
    intro t hh
    exact ⟨div_nonneg hh.1 hr.le,(div_le_iff₀' hr).mpr hh.2⟩
  have key : (f ∘ W.map) ∘ U.go = (f ∘ T.go) ∘ (fun t : ℝ => t/r) := by
    ext t
    simp only [U,Function.comp_apply,W.map.apply_symm_apply]
  refine ⟨_,U,?_⟩
  rw [key]
  exact ht.pull U.nonneg m (fun _ _ _ _ hst => div_le_div_of_nonneg_right hst hr.le)

theorem through (N : Ruler) (n : ℕ) (he : ε ∈ Icc (0:ℝ) 1) :
    ∃ e, fitsR N (terrain n ε) e 400 :=
  finite_transfer (wind n) (from_coord N (aisle he))

end Route.Gate
