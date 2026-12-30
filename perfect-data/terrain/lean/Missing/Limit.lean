import Missing.Hollow

/-! Every positive accumulation height of possible passes is a degenerate
critical height of every representative, even when the height is excluded. -/

noncomputable section

open Filter MeasureTheory Set Topology Metric MountainPasses
open scoped ContDiff Real ENNReal

namespace Missing

open Paired Paired.Sard

variable {f : Plane → ℝ} {s t c R δ : ℝ} {p : Plane} {U : Set Plane}

private theorem singular_global (h : Admissible f) (hs : 0 < s)
    (ha : s ∈ closure (choices (Measure.map f ground) \ {s})) :
    ∃ p ∈ Sard.inner, f p = s ∧ fderiv ℝ f p = 0 ∧
      ¬ (fderiv ℝ (fderiv ℝ f) p).IsInvertible := by
  let Z := {q ∈ frame | fderiv ℝ f q = 0 ∧ f q ≠ s}
  have hsub : closure Z ⊆ frame := closure_minimal (fun _ hq => hq.1) frame_compact.isClosed
  have hz := frame_compact.of_isClosed_subset isClosed_closure hsub
  have hsub' : choices (Measure.map f ground) \ {s} ⊆ f '' closure Z := by
    rintro t ⟨ht,hts⟩
    obtain ⟨q,hq,he,hd⟩ := reference_critical h ht
    exact ⟨q,subset_closure (show q ∈ Z from
      ⟨inner_sub hq,hd,fun hm => hts (he.symm.trans hm)⟩),he⟩
  obtain ⟨p,hp,hps⟩ := closure_minimal hsub' (hz.image h.smooth.continuous).isClosed ha
  have hi : p ∈ Sard.inner := by_contra (fun hm =>
    hs.ne' (hps.symm.trans (h.rim _ (hsub hp) hm)))
  have hd : fderiv ℝ f p = 0 := closure_minimal
    (show Z ⊆ {q | fderiv ℝ f q = 0} from fun _ hq => hq.2.1)
    (isClosed_eq (h.smooth.continuous_fderiv (by simp)) continuous_const) hp
  refine ⟨p,hi,hps,hd,?_⟩
  rintro ⟨A,hA⟩
  have hd' := ((h.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt
    (x := p)).hasStrictFDerivAt (by simp)
  rw [← hA] at hd'
  have hbad : Zᶜ ∈ 𝓝 p := by
    filter_upwards [hd'.eventually_left_inverse] with q hq
    intro hZ
    rw [hZ.2.1, ← hd, hd'.localInverse_apply_image] at hq
    exact hZ.2.2 (hq ▸ hps)
  exact (mem_closure_iff_frequently.mp hp) hbad

/-- Section 10.1 with the neighbourhood convention of the manuscript. -/
theorem mandatory_singular (h : LocalTerrain f) (hs : 0 < s)
    (ha : s ∈ closure (choices (Measure.map f ground) \ {s})) :
    ∃ p ∈ Sard.inner, f p = s ∧ fderiv ℝ f p = 0 ∧
      ¬ (fderiv ℝ (fderiv ℝ f) p).IsInvertible := by
  obtain ⟨g,hg,he,hμ,_⟩ := local_representative h
  rw [← hμ] at ha
  obtain ⟨p,hp,hps,hd,hi⟩ := singular_global hg hs ha
  have hf : g =ᶠ[𝓝 p] f := he.eventuallyEq.filter_mono
    (le_principal_iff.mpr (mem_of_superset (inner_open.mem_nhds hp) inner_sub))
  refine ⟨p,hp,?_,?_,?_⟩
  · rwa [← hf.eq_of_nhds]
  · rwa [← hf.fderiv_eq]
  · rwa [← (hf.fderiv (𝕜 := ℝ)).fderiv_eq]

end Missing
