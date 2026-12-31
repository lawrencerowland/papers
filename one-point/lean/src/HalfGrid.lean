import DoubleMarks
import BoundedReader
/-! A uniformly recurrent word with bounded grid width requires twice as much width as each irredundant plan away from its start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
open Blue.Orbit
variable {w : Word} {n m d k b t i : ℕ} {p : Inside.Beta} {R : Set Inside.Beta}
variable {s : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}

theorem twice_cost (a : gridWidth w d) (r : Uniform w) (l : Orbit.start w ∉ s)
    (h : irredundant Orbit.step (Orbit.start w) (s : Set _)) : 2*s.card ≤ d := by
  obtain ⟨L,_,u⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,v,e,y⟩ := fixed_in_each (Orbit.cont w) (Orbit.minimal r) (Orbit.start w) u
  let f := travel (@Orbit.step w) p
  have b := minimal_on_powers h
  have i : InjOn f ↑s := finite_separated (Orbit.cont w) s.finite_toSet h _ (travel_in _ _)
  have j : Disjoint s (s.image f) := by
    rw [←Finset.disjoint_coe,Finset.coe_image]
    exact disjoint_second (Orbit.cont w) u v e y s.finite_toSet h l
  have t : (↑(s ∪ s.image f) : Set _) ⊆ allPowers w := by
    rw [Finset.coe_union,Finset.coe_image]
    refine union_subset b ?_
    rintro _ ⟨z,q,rfl⟩ m l
    exact power_incl (Orbit.cont w) (b q _ l) (travel_power e l _ _)
  have z := small_sample a t
  rwa [Finset.card_union_of_disjoint j,Finset.card_image_of_injOn i,←two_mul] at z

theorem half_states {Q : Type} [Fintype Q] {D : Reader Q} {x : Q} {o : Q → Bool}
    (a : firstState D x) (r : Uniform (readerWord D x o)) (z : o x = false)
    {s : Finset (Orbit.Phase (readerWord D x o))} (u : (s : Set _) ⊆ onLamp (readerWord D x o))
    (h : irredundant Orbit.step (Orbit.start (readerWord D x o)) (s : Set _)) :
    2*s.card ≤ Fintype.card Q := by
  refine twice_cost (reader_width a o) r (fun b => ?_) h
  have l : readerWord D x o 0 = o x := congrArg o (a 0)
  exact Bool.false_ne_true (z.symm.trans (l.symm.trans (u b)))
end
end Lens

#print axioms Lens.twice_cost
#print axioms Lens.half_states
