import Missing.Bend
import Missing.Finite

/-! One reference hill for the finite, complete and bounded comparisons.
This statement spells out the order of the choices. -/
noncomputable section
open Filter MeasureTheory Set Topology Paired
open scoped ContDiff
namespace Missing
open Paired.Sard

/-- The named example, using the same survey throughout. The bound on
the Hessian is imposed only in the final pair of assertions. -/
theorem one_survey :
    ∃ g : Plane → ℝ, LocalTerrain g ∧ bestPass g = 450 ∧
      (∀ h : ℝ, (∃ f, LocalTerrain f ∧ Measure.map f ground = Measure.map g ground ∧
          bestPass f = h) ↔ ∃ n : ℕ, h = 400 + 50 / 2^n) ∧
      (∀ f, LocalTerrain f → Measure.map f ground = Measure.map g ground →
        ∃ p ∈ Sard.inner, f p = 400 ∧ fderiv ℝ f p = 0 ∧
          ¬ (fderiv ℝ (fderiv ℝ f) p).IsInvertible) ∧
      (∀ S : Finset ℝ, ∀ m ∈ Ioo (0:ℝ) 800,
        ∃ f, LocalTerrain f ∧ bestPass f = m ∧ ∀ z ∈ S, aboveArea f z = aboveArea g z) ∧
      ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ H : ℝ, H₀ ≤ H →
        bounded g H ∧
        (∀ z : ℝ, |z-400| < ρ → ∃ f, LocalTerrain f ∧ bounded f H ∧ bestPass f = 400 ∧
          aboveArea f z = aboveArea g z) ∧
        ∀ r : ℝ, 0 < r → ∃ l ∈ Ioo (400-r) 400, ∃ u ∈ Ioo 400 (400+r),
          ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧
            ∀ f, LocalTerrain f → bounded f H →
              |aboveArea f l - aboveArea g l| ≤ η →
              |aboveArea f u - aboveArea g u| ≤ η → δ ≤ |bestPass f-400| := by
  obtain ⟨μ,F,_,_,he,ha,hs,hf,_⟩ := halving_corner
  obtain ⟨h,hμ,hb⟩ := hf 0
  have hg : LocalTerrain (F 0) :=
    ⟨⟨univ,isOpen_univ,subset_univ _,h.smooth.contDiffOn⟩,h.rim,h.pos,h.left,h.right,h.maxima⟩
  refine ⟨F 0,hg,by rw [hb];norm_num [level],?_,?_,?_,?_⟩
  · intro h'
    rw [hμ]
    rw [neighbourhood_choices] at he
    have hh := Set.ext_iff.mp he h'
    simpa only [mem_setOf_eq,mem_range,level,eq_comm] using hh
  · intro f hf' hv
    apply mandatory_singular hf' (by norm_num)
    rw [hv,hμ,diff_singleton_eq_self ha,he]
    exact in_closure
  · exact fun S _ hm => finite_readings hg S hm
  exact two_minimal hg (by norm_num) (by rw [hμ]; exact hs)

end Missing
