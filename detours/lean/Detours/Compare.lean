import Detours.Relabel

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {s d : ℝ}

/-- A single constant must work in both directions over a whole tail. -/
def separateOrders (f g : Plane → ℝ) :=
  ∀ C > (0:ℝ), ∀ a > (0:ℝ), ∃ δ ∈ Ioo 0 a,
    C * L g δ < L f δ ∨ C * L f δ < L g δ

theorem budget_at (hf : Admissible f) (hp : bestPass f = 400) (hs : s < 400) :
    crosses f s d ↔ L f (400-s) ≤ d := by
  have h := attained hf (sub_pos.mpr hs)
  rw [hp,sub_sub_cancel] at h
  exact ⟨h.2 d,Water.Detour.longer h.1⟩

end Jump
end Detours
