import Missing.One

/-! Same bound, same survey, same neighbourhood. In particular the bounded
class for the two-reading conclusion contains the reference hill itself. -/
noncomputable section
open Filter MeasureTheory Set Topology Paired
open scoped ContDiff
namespace Missing
open Paired.Sard

theorem has_bound {g : Plane → ℝ} (hg : LocalTerrain g) :
    ∃ H : ℝ, 0 < H ∧ bounded g H := by
  obtain ⟨f,hf,he,_,_⟩ := local_representative hg
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  obtain ⟨B,hB⟩ := frame_compact.exists_bound_of_continuousOn
    (hd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max B 1,by positivity,?_⟩
  intro p hp
  have he' : f =ᶠ[𝓝 p] g := he.eventuallyEq.filter_mono
    (le_principal_iff.mpr (mem_of_superset (inner_open.mem_nhds hp) inner_sub))
  rw [← (he'.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact (hB p (inner_sub hp)).trans (le_max_left _ _)

def aboveArea (g : Plane → ℝ) (z : ℝ) := (Measure.map g ground).real (Ioi z)

/-- Exactly two local area-above-height readings are needed. The competing
hill for a single reading may depend on its level. The same bound applies to
the reference and to the entire comparison. -/
theorem two_minimal {g : Plane → ℝ} (hg : LocalTerrain g) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 800)
    (hs : sparseAt (Measure.map g ground) m) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ H : ℝ, H₀ ≤ H →
      bounded g H ∧
      (∀ z : ℝ, |z-m| < ρ → ∃ f, LocalTerrain f ∧ bounded f H ∧ bestPass f = m ∧
        aboveArea f z = aboveArea g z) ∧
      ∀ r : ℝ, 0 < r → ∃ l ∈ Ioo (m-r) m, ∃ u ∈ Ioo m (m+r),
        ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ f, LocalTerrain f → bounded f H →
            |aboveArea f l - aboveArea g l| ≤ η →
            |aboveArea f u - aboveArea g u| ≤ η → δ ≤ |bestPass f-m| := by
  letI := ground_finite
  obtain ⟨B,hB,hg'⟩ := has_bound hg
  obtain ⟨K,hK,ρ,hρ,ht⟩ := Single.one_reading hg hm
  refine ⟨max B K,by positivity,ρ,hρ,?_⟩
  intro H hH
  obtain ⟨hb,hk⟩ := max_le_iff.mp hH
  refine ⟨fun p hp => (hg' p hp).trans hb,?_,?_⟩
  · intro z hz
    obtain ⟨f,hf,hf',hpass,he⟩ := ht z hz
    exact ⟨f,hf,fun p hp => (hf' p hp).trans hk,hpass,he⟩
  intro r hr
  obtain ⟨l,hl,u,hu,η,hη,δ,hδ,hh⟩ := two_readings hm hs (hK.trans_le hk) hr
  refine ⟨l,hl,u,hu,η,hη,δ,hδ,?_⟩
  intro f hf hf' ha hb'
  exact le_of_not_gt fun hx => by
    obtain ⟨p,hp,hp'⟩ := hh f hf hx ha hb'
    exact hp'.not_ge (hf' p hp)

end Missing
