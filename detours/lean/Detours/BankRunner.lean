import Detours.BankPass

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Descent Waves.Route

theorem line_cost (N : Plan) : Account (mapHill N still ∘ runnerLine) (-1) 1 400 := by
  have hh : mapHill N still ∘ runnerLine = hills one ∘ routeMap := by
    ext t
    simp only [Function.comp_apply,see,ridge_exact,ref_height]
  exact hh.symm ▸ list_drops

/-- One route and clock chosen even before the bending plan. -/
theorem standard : ∃ d ≤ (264:ℝ), ∃ T : Trip frame P Q d,
    ∀ N : Plan, costed T (mapHill N still) 400 ∧
      ∀ L, Slider L → ∀ t : ℝ, 400 ≤ mapHill N L (T.go t) := by
  have hc : Continuous seconds := by
    have hs := spent_cont
    unfold seconds Last.quiet west;fun_prop
  have h := retime_image (γ := runnerLine) (f := mapHill one still)
    (show (-1:ℝ) ≤ 1 by norm_num) (fun _ ht => in_yard ht)
    hc.continuousOn (fun _ _ _ ht h => time_change ht h) (line_cost one)
  rw [starts,ends] at h
  obtain ⟨T,hT,hi⟩ := h
  let d := seconds 1-seconds (-1)
  have hn : 0 ≤ d := T.nonneg
  refine ⟨d,time_cap,⟨T.go,T.nonneg,T.start,T.stop,fun t => (T.inside t).1,T.speed⟩,?_⟩
  intro N
  have he : mapHill N still ∘ T.go = mapHill one still ∘ T.go := by
    ext t
    obtain ⟨u,_,hu⟩ := hi t
    simp only [Function.comp_apply,← hu,see,ridge_exact]
  rw [← he] at hT
  constructor
  · have hm : Monotone (fun x => d * Down.clock x) :=
      fun _ _ h => mul_le_mul_of_nonneg_left (Down.clock_mono h) hn
    have hu : MapsTo (fun x => d * Down.clock x) times (Icc 0 d) := by
      intro t ht
      exact ⟨mul_nonneg hn (Down.clock_in ht).1,
        (mul_le_mul_of_nonneg_left (Down.clock_in ht).2 hn).trans_eq (mul_one d)⟩
    exact account_iff.mp (hT.pull (by norm_num) hu (hm.monotoneOn _))
  intro L hL t
  change 400 ≤ mapHill N L (T.go t)
  obtain ⟨u,hu,hq⟩ := hi t
  rw [← hq,see]
  exact route_dry N hL hu

theorem dry_table (N : Plan) {L M : ℝ → ℝ} (hL : Slider L) (hM : Slider M)
    (a d : ℝ) : crosses (mapHill N L) a d ↔ crosses (mapHill N M) a d := by
  rcases le_or_gt a 400 with h|h
  · unfold crosses;rw [identical N hL hM h]
  have no {F : ℝ → ℝ} (_hF : Slider F) : ¬ crosses (mapHill N F) a d := by
    intro hd
    apply h.not_ge
    obtain ⟨T⟩ := hd
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc T.nonneg
      (Y_cont.comp T.lipschitz.continuous).continuousOn
      (show (0:ℝ) ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) d) by
        simp only [Function.comp_apply,T.start,T.stop,Y_left,Y_right];norm_num)
    have hr : (wrap.map (T.go u)).1 = 0 := hu
    apply (T.inside u).2.trans
    change plain N F ((wrap.map (T.go u)).2,(wrap.map (T.go u)).1) ≤ 400
    rw [hr]
    exact (plain_max _ _ _ (show (0:ℝ) ∈ strip by norm_num [strip])).trans_eq pass_row
  exact iff_of_false (no hL) (no hM)

end Bank
end Detours
