import Landscape.Finite
import Landscape.Diagonal

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
namespace Landscape

variable {N : Ruler} {d b r e : ℝ} {f g : Plane → ℝ}

variable {F G : TerrainSet}


def twins : TerrainSet := {east,west}

theorem both_nonempty : twins.Nonempty := ⟨east,Or.inl rfl⟩

theorem both_smooth : ∀ f ∈ twins, Admissible f := by
  rintro f (rfl|h)
  · exact east_ok
  rw [mem_singleton_iff] at h
  exact h.symm ▸ west_ok

theorem individual (N : Ruler) (b : ℝ) :
    (∃ d, fitsR N east d b) ↔ 400 ≤ b := by
  constructor
  · rintro ⟨d,h⟩
    exact first_budget h
  intro h
  exact ⟨5,legible.bigger (east_fits N) h⟩

theorem common_lower (h : Shared N twins b d) : 412 ≤ b := by
  obtain ⟨T,hT⟩ := h
  exact both_cost (hT east (Or.inl rfl)) (hT west (Or.inr rfl))

theorem single_best (N : Ruler) (h : 412 ≤ b) : Shared N twins b (2*N.diag) := by
  obtain ⟨T,hT,hU⟩ := same_line N
  refine ⟨T,?_⟩
  intro f hf
  have hf' : f = east ∨ f = west := hf
  rcases hf' with rfl|rfl
  · exact hT.bigger h
  exact hU.bigger h

theorem first_shared (N : Ruler) (b : ℝ) :
    (∃ d, Shared N twins b d) ↔ 412 ≤ b :=
  ⟨fun ⟨_,h⟩ => common_lower h,fun h => ⟨_,single_best N h⟩⟩

theorem cliff (N : Ruler) (b : ℝ) (hr : 1 ≤ r) :
    Defensible N twins b r ↔ 412 ≤ b := by
  rw [split_choice]
  constructor
  · rintro ⟨d,hd,_⟩
    exact common_lower hd
  intro h
  refine ⟨_,single_best N h,?_⟩
  rintro e ⟨f,_,he⟩
  exact (direct_distance he).trans (le_mul_of_one_le_left
    (by linarith [(minimum N he).1]) hr)

theorem values (N : Ruler) (b : ℝ) (hb : 400 ≤ b) :
    ∃ d, shortestR N east b d ∧ shortestR N west b d := by
  obtain ⟨u,hu⟩ := (individual N b).mpr hb
  obtain ⟨d,hd,hle⟩ := attained east_ok.smooth.continuous hu
  exact ⟨d,⟨hd,hle⟩,(record east_ok N d b).mp hd,fun e he =>
    hle _ ((record east_ok N e b).mpr he)⟩

theorem different : east ≠ west := by
  intro eq
  have h : west (1.5,0) = 400 := eq ▸ (show east (1.5,0) = 400 from Gate.pass_point 0)
  change east (-1.5,-(0:ℝ)) = 400 at h
  rw [neg_zero] at h
  linarith [distant (show (-1.5:ℝ) ≤ 0 by norm_num)]

theorem both_records (N : Ruler) :
    Route.routes N east = Route.routes N west := by
  ext x
  exact record east_ok N _ _

end Landscape
