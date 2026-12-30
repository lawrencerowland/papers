import Missing.Exclude
import Missing.Survey

/-! The missing pass. The law is selected once, before the desired height.
All compatible hills enter the converse inclusion. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

variable {E : Set ℝ}

theorem all_cuts {P : Plan E} (W : Cut P) :
    choices (Measure.map W.hill ground) = E \ {P.m} := by
  apply Subset.antisymm W.upper_inclusion
  intro s hs
  obtain ⟨V,hV⟩ := cut_for P hs
  exact ⟨V.hill,V.admissible,V.area_equal W,V.pass.trans hV⟩

/-- Theorem A and the two bounds on the common survey at its missing minimum. -/
theorem sparse_survey (hc : IsCompact E) (hn : E.Nontrivial)
    (hb : E ⊆ Ioo (0:ℝ) 800) (hz : BoxZero E) :
    ∃ μ : Measure ℝ, choices μ = E \ {sInf E} ∧ sparseAt μ (sInf E) := by
  obtain ⟨P⟩ := has_plan ⟨hc,hn.nonempty,hb,hz⟩ hn
  have hm : P.M ∈ E \ {P.m} := ⟨P.last.1,P.gap.ne'⟩
  obtain ⟨W,_⟩ := cut_for P hm
  exact ⟨Measure.map W.hill ground,by rw [P.first.csInf_eq,all_cuts W],
    by rw [P.first.csInf_eq];exact W.sparse⟩

/-- Theorem A in the published model. -/
theorem missing_minimum (hc : IsCompact E) (hn : E.Nontrivial)
    (hb : E ⊆ Ioo (0:ℝ) 800) (hz : BoxZero E) :
    ∃ μ : Measure ℝ, choices μ = E \ {sInf E} := by
  obtain ⟨μ,h,_⟩ := sparse_survey hc hn hb hz
  exact ⟨μ,h⟩

/-- Neighbourhood smoothness suffices. The term on the left independently
specifies the compatibility condition in the original question. -/
theorem exact_survey (hc : IsCompact E) (hn : E.Nontrivial)
    (hb : E ⊆ Ioo (0:ℝ) 800) (hz : BoxZero E) :
    ∃ μ : Measure ℝ, ∀ s : ℝ,
      (∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧ bestPass f = s)
        ↔ s ∈ E ∧ s ≠ sInf E := by
  obtain ⟨μ,h⟩ := missing_minimum hc hn hb hz
  rw [neighbourhood_choices] at h
  exact ⟨μ,fun s => Set.ext_iff.mp h s⟩

end Missing
