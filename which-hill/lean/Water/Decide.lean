import Water.Hide
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

open Wrap Spiral
variable {u v x y z : ℝ}

/-! Reparametrise the same motion. The observation is independent of
the chosen closed set and even of the dimension of the controls. -/

def crossing (g : Plane → ℝ) (b : Prop) :=
  Admissible g ∧ link g 400 ∧ bestPass g = 400 ∧
  (∀ a : ℝ, a ∈ floors g ↔ a < 400 ∨ (a = 400 ∧ b)) ∧
  (∀ d : ℝ, feasible g d ↔ 400 < d ∨ (d = 400 ∧ b))

theorem prescribed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (h : IsClosed A) :
    ∃ G : E → Plane → ℝ, ContDiff ℝ ∞ (fun p : E × Plane => G p.1 p.2) ∧
    (∀ t, crossing (G t) (t ∈ A) ∧ same (G t) (hill 0)) ∧
      ∀ s t, same (G s) (G t) := by
  obtain ⟨k,hk,hc,_⟩ := h.isOpen_compl.exists_smooth_support_eq
  refine ⟨hill ∘ k,?_,?_,fun s t => at_the_limit.2.2 _ _⟩
  · have he := family.comp (show ContDiff ℝ ∞ (fun p : E × Plane => (k p.1,p.2))
      from (hc.comp contDiff_fst).prodMk contDiff_snd)
    exact he
  intro t
  have hz : t ∈ A ↔ k t = 0 := by
    rw [← Function.notMem_support,hk,mem_compl_iff,not_not]
  refine ⟨?_,at_the_limit.2.2 _ _⟩
  rw [hz]
  exact outcome _

end Water.Last
