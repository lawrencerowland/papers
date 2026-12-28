import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

noncomputable section

open Set
namespace Grooves
namespace Budgets

def value (X : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) := sInf (F '' X)

def leastDistance (X : Set (ℝ × ℝ)) (b : ℝ) := sInf {d | (d,b) ∈ X}

def horizontalGrowth (F : ℝ × ℝ → ℝ) :=
  ∀ d b r : ℝ, 0 ≤ r → F (d+r,b) ≤ F (d,b)+r

variable {X Y : Set (ℝ × ℝ)} {D B r : ℝ} {F : ℝ × ℝ → ℝ}

/-- The forward witnesses have zero cost. The reverse witnesses use only distance. -/
theorem edist_bound (hr : 0 ≤ r) (hXY : X ⊆ Y)
    (hshift : ∀ d b, (d,b) ∈ Y → (d+r,b) ∈ X) :
    EMetric.hausdorffEdist X Y ≤ ENNReal.ofReal r := by
  apply EMetric.hausdorffEdist_le_of_mem_edist
  · exact fun p hp => ⟨p,hXY hp,by simp⟩
  rintro ⟨d,b⟩ hp
  refine ⟨(d+r,b),hshift d b hp,?_⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  simp [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hr, hr]

theorem corner_bounds (hl : ∀ x ∈ X, (D,B) ≤ x) (hu : (D+r,B) ∈ X)
    (hf : Monotone F) :
    F (D,B) ≤ value X F ∧ value X F ≤ F (D+r,B) := by
  have hlo : F (D,B) ∈ lowerBounds (F '' X) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hf (hl x hx)
  exact ⟨le_csInf ⟨_,mem_image_of_mem F hu⟩ hlo,
    csInf_le ⟨_,hlo⟩ (mem_image_of_mem F hu)⟩

theorem distance_bounds (hl : ∀ x ∈ X, (D,B) ≤ x) {b : ℝ} (hu : (D+r,b) ∈ X) :
    D ≤ leastDistance X b ∧ leastDistance X b ≤ D+r := by
  have hlo : D ∈ lowerBounds {d | (d,b) ∈ X} := fun d h => (hl (d,b) h).1
  exact ⟨le_csInf ⟨_,hu⟩ hlo, csInf_le ⟨_,hlo⟩ hu⟩

theorem exact_corner (hl : ∀ x ∈ Y, (D,B) ≤ x) (hu : (D,B) ∈ Y)
    (hf : Monotone F) : value Y F = F (D,B) := by
  have h := corner_bounds (r := 0) hl (by simpa using hu) hf
  exact le_antisymm (by simpa using h.2) h.1

end Budgets
end Grooves
