import Detours.Reference

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Ridge
variable {R : ℕ → ℝ → ℝ} {ε : ℝ}

def Handles (f : Plane → ℝ) (R : ℕ → ℝ → ℝ) :=
  Admissible f ∧ bestPass f = 400 ∧ ContinuousOn (L f) (Ioi 0) ∧ crosses f 400 265 ∧
    ∀ i, ∀ η > (0:ℝ), ∃ g, Fits f g (R i) η

/-- One survey for the whole list. The tolerated strip may be chosen afterwards. -/
theorem common_reference (hR : ∀ i, Target (R i)) (he : 0 < ε) :
    ∃ h, Relabel h ∧ (∀ s, ε ≤ |s-400| → h s = s) ∧ (∀ s, |h s - s| < ε) ∧
      Handles (h ∘ Last.hill 0) R := by
  obtain ⟨t,G,ht⟩ := common_grid hR
  obtain ⟨h,S⟩ := G.change he
  have hc := S.clean (Ridge.constant 0)
  rw [show land (fun _ => 0) = Last.hill 0 from rfl] at hc
  refine ⟨_,S.toRelabel,S.fixed,S.near,S.terrain (Last.outcome 0).1,
    S.floor (Last.outcome 0).1 (Last.outcome 0).2.2.1,hc,S.base_trip,?_⟩
  exact fun i _ hη => (hR i).fit G (ht i) S hη

theorem finite_tolerance (P : Finset Plane) (A : Finset ℝ) (hA : 400 ∉ A) (he : 0 < ε) :
    ∃ η ∈ Ioo 0 ε, (∀ p ∈ P, p.1 ∉ Ioo (0:ℝ) η) ∧ (∀ a ∈ A, η ≤ |a-400|) := by
  have hP : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ p ∈ P, p.1 ∉ Ioo (0:ℝ) η := by
    rw [eventually_all_finset]
    intro p _
    rcases le_or_gt p.1 0 with h|h
    · exact Eventually.of_forall (fun _ hh => h.not_gt hh.1)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h)]
      with η hη
    exact fun hh => hη.not_ge hh.2.le
  have hT : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ a ∈ A, η ≤ |a-400| := by
    rw [eventually_all_finset]
    intro a ha
    have hn : a ≠ 400 := by rintro rfl;exact hA ha
    exact eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (abs_pos.mpr (sub_ne_zero.mpr hn)))
  exact ((show ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo 0 ε from Ioo_mem_nhdsGT he).and (hP.and hT)).exists

/-- A finite set of spot heights, and even entire dry sets at finitely many
test levels other than 400, can be requested after the common map is fixed. -/
theorem Handles.tests {f : Plane → ℝ} (H : Handles f R)
    (P : Finset Plane) (A : Finset ℝ) (hA : 400 ∉ A) (he : 0 < ε) :
    ∃ η ∈ Ioo 0 ε, ∀ i, ∃ g, Fits f g (R i) η ∧
      (∀ p ∈ P, g p = f p) ∧
      (∀ a ∈ A, Water.Detour.dry g a = Water.Detour.dry f a) := by
  obtain ⟨η,hη,hp,ha⟩ := finite_tolerance P A hA he
  refine ⟨η,hη,fun i => ?_⟩
  obtain ⟨g,hg⟩ := H.2.2.2.2 i η hη.1
  have hl := hg.2.2.2.2.2.1
  have hd := hg.2.2.2.2.2.2.2.1
  refine ⟨g,hg,?_,fun a h => hd a (ha a h)⟩
  intro p h
  by_contra h'
  exact hp p h (hl p h').1

end Collection
end Detours
