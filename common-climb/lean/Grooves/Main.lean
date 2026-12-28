import Grooves.Witness
import Grooves.Rim

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape Route

/-- Ascending variation, with the same ground path on every member. -/
def OneWalk (N : Ruler) (F : TerrainSet) (b d : ℝ) : Prop :=
  ∃ T : Journey N P Q d, ∀ f ∈ F, climbsAtMost f T b

theorem shared_iff {N : Ruler} {F : TerrainSet} {b d : ℝ}
    (h : ∀ f ∈ F, Admissible f) :
    Landscape.Shared N F b d ↔ OneWalk N F b d := by
  unfold Landscape.Shared OneWalk
  apply exists_congr
  intro T
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hf
  exact Landscape.ascent_iff (h f hf) T

theorem fixed_cap (N : Ruler) :
    ∃ T : Journey N P Q 8, ∀ f L, Admissible f → SlopeCap f L → climbsAtMost f T L := by
  obtain ⟨T,hT⟩ := rim_route N
  exact ⟨T,fun f L hf hc => (Landscape.ascent_iff hf T).mp (hT f L hf hc)⟩

theorem pair_ok {f g : Plane → ℝ} (h : Matched f g) : ∀ u ∈ ({f,g} : TerrainSet), Admissible u := by
  rintro u (rfl|hu)
  · exact h.2.1
  rw [mem_singleton_iff.mp hu]
  exact h.2.2.1

theorem some_walk {f g : Plane → ℝ} (h : Matched f g) :
    ∃ L, ∀ N, OneWalk N {f,g} L 8 := by
  obtain ⟨a,ha⟩ := has_cap h.2.1
  obtain ⟨b,hb⟩ := has_cap h.2.2.1
  refine ⟨max a b,?_⟩
  intro N
  obtain ⟨T,hT⟩ := fixed_cap N
  refine ⟨T,?_⟩
  rintro u (rfl|hu)
  · exact hT _ _ h.2.1 (bigger_cap ha (le_max_left a b))
  rw [mem_singleton_iff.mp hu]
  exact hT _ _ h.2.2.1 (bigger_cap hb (le_max_right a b))

/-- The gap can be as large as requested at any fixed, positive accuracy.
    One actual walk remains possible at a sufficiently generous budget. -/
theorem no_ceiling (δ M : ℝ) (hd : 0 < δ) (hM : 0 ≤ M) :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p - g p| ≤ δ) ∧
      (∃ L, ∀ N, OneWalk N {f,g} L 8) ∧
      ∀ (N : Ruler) (b d : ℝ), OneWalk N {f,g} b d → 400+M < b := by
  obtain ⟨f,g,hm,hp,hb⟩ := arbitrary δ M hd hM
  exact ⟨f,g,hm,hp,some_walk hm,fun N b d hw =>
    hb N b d ((shared_iff (pair_ok hm)).mpr hw)⟩

end Grooves
