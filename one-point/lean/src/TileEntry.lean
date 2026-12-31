import Anywhere
import FinitelyManyImages
/-! For every start in a minimal subshift tiled at unbounded lengths with at most d blocks, passing the finite inspections is equivalent to a finite entering plan for every open target. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {w : Word} {m n i j k d t : ℕ} {x y : Orbit.Phase w}
variable {F : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}
variable {L R : Set Inside.Beta} {p : Inside.Beta}

theorem finite_values (a : boundedTiles w d) (v : Inside.RightSide.minimalRight R) :
    (rightMarks Orbit.step x R).Finite := by
  refine distal_finite (x:=x) a ?_ (periodic_separate (Orbit.cont w)
    (selected_together (Orbit.cont w) v))
  rintro _ ⟨p,_,e,rfl⟩ m l
  exact travel_power e l _ _

theorem tile_price (a : boundedTiles w d) (m : Uniform w)
    (h : irredundant Orbit.step x K) :
    ∃ F : Finset (Orbit.Phase w), ↑F = K ∧
      (K = {x} ∨ (x ∉ K ∧ 2*F.card ≤ d)) := by
  have f := finite_irredundant a h
  refine ⟨f.toFinset,f.coe_toFinset,?_⟩
  by_cases b : x ∈ K
  · exact Or.inl (h.2 _ (singleton_subset_iff.mpr b)
      (carries_self (Orbit.cont w) (Orbit.minimal m) x)).symm
  exact Or.inr ⟨b,anywhere_bound a m (fun l => b (f.mem_toFinset.mp l))
    (by rw [f.coe_toFinset];exact h)⟩

theorem tile_extract (a : boundedTiles w d) (r : Uniform w) (o : IsOpen U)
    (c : IsClosed K) (v : inspectsFromInside Orbit.step x K U) :
    ∃ J ⊆ K, irredundant Orbit.step x J ∧ J ⊆ closure U ∧ approaches Orbit.step J U ∧
      ∃ F : Finset (Orbit.Phase w), ↑F = J ∧ (J = {x} ∨ (x ∉ J ∧ 2*F.card ≤ d)) := by
  obtain ⟨R,h,t,l⟩ := finite_inner_set (Orbit.cont w) (Orbit.minimal r) o c v
  have f := finite_values (x:=x) a h
  have e := finite_right_plan (Orbit.cont w) h f
  have p := finite_right_entry (Orbit.cont w) (Orbit.minimal r) o h l f
  exact ⟨_,t,e,p.1,p.2,tile_price a r e⟩

theorem tile_open (a : boundedTiles w d) (r : Uniform w) (o : IsOpen U) :
    Inside.RightSide.hyper (positiveDates (Diary Orbit.step x U)) ↔
      ∃ F : Finset (Orbit.Phase w), (↑F : Set _) ⊆ closure U ∧
        irredundant Orbit.step x ↑F ∧ approaches Orbit.step ↑F U ∧
        ((↑F : Set _) = {x} ∨ (x ∉ F ∧ 2*F.card ≤ d)) := by
  constructor
  · intro h
    obtain ⟨K,_,c,v⟩ := (open_inspections (Orbit.cont w) (Orbit.minimal r) o).mp h
    obtain ⟨_,_,e,u,p,F,rfl,t⟩ := tile_extract a r o c v
    exact ⟨F,u,e,p,t⟩
  rintro ⟨_,_,e,p,_⟩
  exact returns_hyper (approach_success (Orbit.cont w) o e.1 p)

theorem tile_dates (a : boundedTiles w d) (r : Uniform w) (o : IsOpen U) :
    Inside.RightSide.hyper (positiveDates (Diary Orbit.step x U)) ↔
      Diary Orbit.step x U ∈ central := by
  refine ⟨fun h => ?_,returns_hyper⟩
  obtain ⟨_,_,e,p,_⟩ := (tile_open a r o).mp h
  exact approach_success (Orbit.cont w) o e.1 p
end
end Lens

#print axioms Lens.finite_values
#print axioms Lens.tile_price
#print axioms Lens.tile_extract
#print axioms Lens.tile_open
#print axioms Lens.tile_dates
