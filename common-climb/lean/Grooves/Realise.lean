import Grooves.Summits
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Dome
variable {s : Spec} (D : Dome s)

theorem feasible (N : Ruler) (b : ℝ) : (∃ d, fitsR N D.land d b) ↔ 400 ≤ b := by
  constructor
  · rintro ⟨d,T,hT⟩
    obtain ⟨t,ht,he⟩ := cross_middle T
    have k := cost_at D.land_ok hT ht
    rw [show T.go t = (0,(T.go t).2) from Prod.ext he rfl] at k
    linarith [D.mid_le (T.go t).2]
  intro hh
  obtain ⟨d,hD⟩ := D.known N
  exact ⟨d,legible.bigger hD hh⟩

theorem land_match : Matched D.land (turn D.land) := by
  have h := D.land_ok
  obtain ⟨d,hd⟩ := D.known euclidean
  have hf := actual_pass h D.mid_le hd
  have hg : bestPass (turn D.land) = 400 := by
    refine actual_pass (turn_ok h) ?_ (fits_turn h hd)
    intro y
    change D.land (-0,-y) ≤ _
    rw [neg_zero]
    exact D.mid_le _
  refine ⟨D.distinct,h,turn_ok h,hf,hg,(turn_law h).symm,
    fun x _ => D.column_measure x,fun x _ => D.column_values x,
    fun x _ => congrArg sSup (D.column_values x),record h,D.feasible,?_⟩
  intro N b
  simp only [← record h,D.feasible]

theorem turn_slope : SlopeCap (turn D.land) s.L := by
  refine ⟨s.lp.le,fun p hp q hq => ?_⟩
  simpa only [neg_dist] using D.land_slope.2 (-p) (neg_in hp) (-q) (neg_in hq)

end Dome

/-- A single smooth disc with the stated readings suffices. In particular,
    the survey equalities and all topological conditions are consequences. -/
theorem realise_from_dome (hc : ∀ s : Spec, Nonempty (Dome s)) {L δ : ℝ} (hδ : 0 < δ) :
    Realised L δ := by
  intro η hp hs hr
  let s : Spec := ⟨L,η,δ,hδ,hp,hs,hr⟩
  obtain ⟨D⟩ := hc s
  exact ⟨D.land,D.land_match,D.land_slope,D.turn_slope,D.close,D.core,⟨D.link⟩⟩

end Sharp
end Grooves
