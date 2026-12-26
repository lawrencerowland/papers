import Detours.DipRuler

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

/-- The public-facing predicate tests the very same timed route on each hill. -/
def costed {d : ℝ} (T : Trip frame P Q d) (f : Plane → ℝ) (B : ℝ) : Prop :=
  Within (fun t => f (T.go (d * Down.clock t))) B

theorem list_drops : Account (hills one ∘ routeMap) (-1) 1 400 := by
  refine ⟨fun t => -level (min t 0),?_,?_⟩
  · norm_num
  intro s t hs hst ht
  have h := tail_drop (show s ∈ times from ⟨hs,hst.trans ht⟩) ⟨hs.trans hst,ht⟩ hst
  simp only [Function.comp_apply,ref_height]
  rw [max_le_iff] at h
  constructor <;> linarith [h.1,h.2]

theorem runner : ∃ d ≤ (267:ℝ), ∃ T : Trip frame P Q d,
    costed T (hills one) 400 ∧ ∀ N : Plan, Agree 2049 one N →
      ∀ t : ℝ, 400 ≤ hills N (T.go t) := by
  have h := retime_image (γ := routeMap) (f := hills one)
    (show (-1:ℝ) ≤ 1 by norm_num) (fun _ ht => inside_route ht)
    reference_cost_cont.continuousOn (fun _ _ _ ht h => reference_speed ht h) list_drops
  rw [route_start,route_end] at h
  obtain ⟨T,hT,hi⟩ := h
  let d := referenceCost 1-referenceCost (-1)
  have hn : 0 ≤ d := T.nonneg
  refine ⟨d,reference_total,
    ⟨T.go,T.nonneg,T.start,T.stop,fun t => (T.inside t).1,T.speed⟩,?_,?_⟩
  · have hm : Monotone (fun x => d * Down.clock x) :=
      fun _ _ h => mul_le_mul_of_nonneg_left (Down.clock_mono h) hn
    have hu : MapsTo (fun x => d * Down.clock x) times (Icc 0 d) := by
      intro t ht
      exact ⟨mul_nonneg hn (Down.clock_in ht).1,
        (mul_le_mul_of_nonneg_left (Down.clock_in ht).2 hn).trans_eq (mul_one d)⟩
    exact account_iff.mp (hT.pull (by norm_num) hu (hm.monotoneOn _))
  intro N he t
  change 400 ≤ hills N (T.go t)
  obtain ⟨u,hu,hq⟩ := hi t
  rw [← hq]
  exact shared_route he hu

theorem stays_bounded {f : Plane → ℝ} (hf : Admissible f) (hp : bestPass f = 400)
    {d : ℝ} (T : Trip frame P Q d) (hT : costed T f 400) (δ : ℝ) (hd : 0 < δ) :
    D f δ ≤ d := by
  apply (attained_D hf hd).2
  refine ⟨T,?_⟩
  intro n τ hm ha hb
  exact (hT n τ hm ha hb).trans (by linarith)

theorem runner_short : ∃ d ≤ (267:ℝ), ∃ T : Trip frame P Q d,
    costed T (hills one) 400 ∧ (∀ δ > 0, D (hills one) δ ≤ d) ∧
      ∀ R : ℝ → ℝ, ∀ k : ℕ, ∀ t : ℝ, 400 ≤ hills (altered R k) (T.go t) := by
  obtain ⟨d,hd,T,hT,hr⟩ := runner
  have hw := works_sway one_slow
  exact ⟨d,hd,T,hT,stays_bounded (valid_land hw) (summit_pass hw) T hT,
    fun R k => hr _ (shared_part R k)⟩

end Descent
end Detours
