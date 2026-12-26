import Detours.DescentWalk
import Detours.Ceiling

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {δ : ℝ} {f : Plane → ℝ}

/-- Charge every downward increment, including repeated ones. -/
theorem subpower_D (hf : Admissible f) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun δ : ℝ => δ^p * D f δ) (𝓝[>] 0) (𝓝 0) := by
  let a := min (p/4) (1/4)
  have ha : 0 < a := by unfold a;positivity
  have ha' : a < 1/2 := by linarith [show a ≤ 1/4 from min_le_right _ _]
  have hap : 0 < p-2*a := by linarith [show a ≤ p/4 from min_le_left _ _]
  obtain ⟨C,_,hc⟩ := shorten hf.smooth ha ha'
  have ht : Tendsto (fun δ : ℝ => C*δ^(p-2*a)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (vanish hap).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (hδ : 0 < δ)) _)
      ((attained hf hδ).1.some.nonneg.trans (floor_le hf hδ))
  filter_upwards [hc,self_mem_nhdsWithin] with δ h hδ
  change 0 < δ at hδ
  obtain ⟨d,hd⟩ := possible hf (show 800-bestPass f < 800-bestPass f+δ/2 by linarith)
  obtain ⟨r,hr,he⟩ := h d _ hd
  rw [show 800-bestPass f+δ/2+δ/2 = 800-bestPass f+δ by ring] at he
  have hm := (attained_D hf hδ).2 r (fits_iff.mpr he)
  apply (mul_le_mul_of_nonneg_left (hm.trans hr) (show 0 ≤ δ^p by positivity)).trans
  rw [Real.rpow_sub hδ]
  exact le_of_eq (by ring)

theorem no_ceiling_D (R : ℝ → ℝ) (hR : Waves.Subpower R) :
    ∃ g : Plane → ℝ, Last.same g (Last.hill 0) ∧ Last.alternatives g 1 ∧
      ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < L g δ ∧ L g δ ≤ D g δ := by
  obtain ⟨g,hg,ha,h⟩ := Waves.no_ceiling R hR
  refine ⟨g,hg,ha,fun C => ?_⟩
  filter_upwards [h C,self_mem_nhdsWithin] with δ he hδ
  exact ⟨he,floor_le ha.1 hδ⟩

/-- A new hill's less restrictive distance can beat even the old hill's
    distance with every dip charged. The comparison holds eventually. -/
theorem outdistance (hf : Admissible f) :
    ∃ g : Plane → ℝ, Last.same g (Last.hill 0) ∧ Last.alternatives g 1 ∧
      ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|D f δ|) < L g δ ∧ L g δ ≤ D g δ :=
  no_ceiling_D _ (subpower_D hf)

end Descent
end Detours
