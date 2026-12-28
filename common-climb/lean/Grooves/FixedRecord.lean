import Grooves.Complete
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
variable {M N : Ruler} {f g : Plane → ℝ} {b d s t : ℝ}

theorem delay {F : TerrainSet} (M : Ruler) (h : OneWalk N F b d) :
    OneWalk M F b (2*d) := by
  obtain ⟨T,hT⟩ := h
  let U : Journey M P Q (2*d) :=
    ⟨T.slow.go,T.slow.nonneg,T.slow.start,T.slow.stop,T.slow.inside,
      fun s t hst => (M.step_le _ _).trans (T.slow.speed _ _ hst)⟩
  refine ⟨U,?_⟩
  intro u hu n τ hm h0 h1
  simp only [U,Journey.slow,show ∀ a : ℝ, 2*d*a/2=d*a from fun a => by ring]
  exact hT u hu n τ hm h0 h1

theorem budgets (M N : Ruler) (f g : Plane → ℝ) : fees M f g = fees N f g := by
  ext b
  constructor
  · rintro ⟨d,h⟩;exact ⟨_,delay N h⟩
  rintro ⟨d,h⟩;exact ⟨_,delay M h⟩

theorem ruler_independent (M N : Ruler) (f g : Plane → ℝ) : price M f g = price N f g :=
  congrArg sInf (budgets M N f g)

theorem root_square : √(2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
theorem eDiag : euclidean.diag = √(2:ℝ) := by
  norm_num [Ruler.diag,euclidean]

end Sharp
end Grooves
