import Detours.BankLevels

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Descent (Y Y_cont Y_left Y_right Account account_iff amplitude)

/-- One clock estimate will work for finite-length walks and for
    continuous walks having no speed bound. -/
structure Journey (N : Plan) (k : ℕ) (δ d τ : ℝ) where
  go : ℝ → Plane
  nonneg : 0 ≤ d
  start : go 0 = P
  stop : go d = Q
  path : ContinuousOn go (Icc 0 d)
  pay : Account (mapHill N (slide k) ∘ go) 0 d (400+δ)
  pace : ∀ s t, 0 ≤ s → s ≤ t → t ≤ d → t-s < τ → |(go s).2-(go t).2| ≤ 1/2048

variable {N : Plan} {k : ℕ} {δ d τ s t : ℝ} {p : Plane}

theorem bar (N : Plan) (k : ℕ) (h : Y p = 0) : mapHill N (slide k) p ≤ 400 := by
  change plain N (slide k) ((wrap.map p).2,Y p) ≤ 400
  rw [h]
  exact (plain_max _ _ _ (show (0:ℝ) ∈ strip by norm_num [strip])).trans_eq pass_row

variable (ha : Slow (frequency N)) (T : Journey N k δ d τ)

theorem visit (T : Journey N k δ d τ) : ContinuousOn (Y ∘ T.go) (Icc 0 d) :=
  Y_cont.comp_continuousOn T.path

include ha in
theorem covered (hs : s ∈ Icc (0:ℝ) d) : 400-δ ≤ mapHill N (slide k) (T.go s) := by
  obtain ⟨v,hb,hv⟩ := T.pay
  have hh := (hv 0 _ le_rfl hs.1 hs.2).2
  simp only [Function.comp_apply,T.start,P,(ok_hill ha (moving_slider k)).left] at hh
  linarith [(hv _ _ hs.1 hs.2 le_rfl).1]

include ha in
theorem after_bar (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) (hy : 0 ≤ Y (T.go s)) :
    mapHill N (slide k) (T.go s) - mapHill N (slide k) (T.go t) ≤ δ := by
  obtain ⟨r,hr,hz⟩ := intermediate_value_Icc hs
    ((visit T).mono (Icc_subset_Icc le_rfl (hst.trans ht)))
    (show (0:ℝ) ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) s) from
      ⟨by simp [T.start],hy⟩)
  have hh := bar N k hz
  obtain ⟨v,hb,hv⟩ := T.pay
  have h1 := (hv 0 r le_rfl hr.1 (hr.2.trans (hst.trans ht))).2
  have h2 := (hv r s hr.1 hr.2 (hst.trans ht)).1
  have h3 := (hv s t hs hst ht).2
  have h4 := (hv t d (hs.trans hst) ht le_rfl).1
  simp only [Function.comp_apply,T.start,P,(ok_hill ha (moving_slider k)).left] at h1 h3
  linarith

theorem walk_clock (h : Last.feasible (mapHill N (slide k)) 400) :
    ∃ τ > 0, Nonempty (Journey N k 0 2 τ) := by
  obtain ⟨X,Z,hw,hf⟩ := h
  let u := fun t : ℝ => t-1
  have hu : MapsTo u (Icc 0 2) times := by
    intro t ht
    exact ⟨by unfold u;linarith [ht.1],by unfold u;linarith [ht.2]⟩
  let γ := fun t => (X (u t),Z (u t))
  have hc : ContinuousOn γ (Icc 0 2) := (hw.1.prodMk hw.2.1).comp
    (show ContinuousOn u (Icc 0 2) by unfold u;fun_prop) hu
  have hv := isCompact_Icc.uniformContinuousOn_of_continuous hc.snd
  obtain ⟨ε,hε,hε'⟩ := Metric.uniformContinuousOn_iff.mp hv (1/2048) (by norm_num)
  have ht := (account_iff.mpr hf).pull (by norm_num : (0:ℝ) ≤ 2) hu
    (fun _ _ _ _ h => sub_le_sub_right h _)
  refine ⟨ε,hε,⟨γ,by norm_num,?_,?_,hc,?_,?_⟩⟩
  · simp [γ,u,P,hw.2.2.1,hw.2.2.2.1]
  · norm_num [γ,u,Q,hw.2.2.2.2.1,hw.2.2.2.2.2.1]
  · rw [add_zero];exact ht
  intro s t hs hst ht h
  rw [← Real.dist_eq]
  exact (hε' _ ⟨hs,hst.trans ht⟩ _ ⟨hs.trans hst,ht⟩
    (by rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)];exact h)).le

end Bank
end Detours
