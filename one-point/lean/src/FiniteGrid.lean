import AlignedLimits
/-! Every closed plan passing the finite tests has a working subplan of bounded size. This needs no recurrence of the word. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
open Blue.Orbit
variable {w : Word} {n m d k b t i : ℕ} {p : Inside.Beta} {R : Set Inside.Beta}
variable {s : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}

theorem powers_start (w : Word) : Orbit.start w ∈ allPowers w := fun _ _ => power_start _ _ _

theorem minimal_on_powers (h : irredundant Orbit.step (Orbit.start w) K) :
    K ⊆ allPowers w := by
  intro y a m l
  have b := prune (cont w) h.1 (power_closed _ _ m) (power_start _ _ _) l
    (fun _ e => power_shift (cont w) e)
  exact ((h.2 _ (inter_subset_left _ _) b).symm.subset a).2

theorem tight_on_powers (h : tightInspection Orbit.step (Orbit.start w) K) :
    K ⊆ allPowers w := by
  obtain ⟨M,_,rfl⟩ := equality_minimal (cont w) h
  intro y a m u
  refine closure_minimal ?_ (power_closed _ _ _) a
  rintro z ⟨q,_,e,rfl⟩
  exact travel_power e u _ _

theorem fixed_price (a : gridWidth w d) (g : K ⊆ allPowers w) :
    ∃ D : Finset (Phase w), (D : Set _) = K ∧ D.card ≤ d ∧
      (Orbit.start w ∉ K → D.card < d) := by
  have f := (grid_finite a).subset g
  let D := f.toFinset
  have e : (D : Set _) = K := f.coe_toFinset
  have b : (D : Set _) ⊆ allPowers w := e.symm ▸ g
  refine ⟨D,e,small_sample a b,fun u => ?_⟩
  have j : Orbit.start w ∉ D := fun q => u (e.subset q)
  have v : (↑(insert (Orbit.start w) D) : Set _) ⊆ allPowers w := by
    rw [Finset.coe_insert]
    exact insert_subset (powers_start w) b
  have l := small_sample a v
  rw [Finset.card_insert_of_not_mem j] at l
  exact l

theorem grid_inspection (a : gridWidth w d) (c : IsClosed K)
    (v : inspections Orbit.step (Orbit.start w) K K) :
    ∃ D : Finset (Phase w), (D : Set _) ⊆ K ∧ D.card ≤ d ∧
      (Orbit.start w ∉ K → D.card < d) ∧ irredundant Orbit.step (Orbit.start w) (D : Set _) := by
  obtain ⟨J,u,h⟩ := pare_inspections c v
  obtain ⟨D,rfl,b,l⟩ := fixed_price a (tight_on_powers h)
  exact ⟨D,u,b,fun q => l (mt (@u _) q),(finite_tight (cont w) D.finite_toSet).mp h⟩
end
end Lens

#print axioms Lens.powers_start
#print axioms Lens.minimal_on_powers
#print axioms Lens.tight_on_powers
#print axioms Lens.fixed_price
#print axioms Lens.grid_inspection
