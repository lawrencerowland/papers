import SyndeticDates
/-! Uniform recurrence in the upper topology means that the whole set fits inside each neighbourhood of itself with bounded waits. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

def fitsAbove (T : X → X) (p : Inside.Beta) (K J : Set X) :=
  ∀ V, IsOpen V → J ⊆ V → {t : ℕ+ | MapsTo T^[t.val] K V} ∈ p

def recursAbove (T : X → X) (K : Set X) :=
  ∀ V, IsOpen V → K ⊆ V → Often (fun t => 0 < t ∧ MapsTo T^[t] K V)

theorem above_point (u : IsClosed J) (h : fitsAbove T p K J) :
    MapsTo (travel T p) K J := by
  intro z w
  apply sealed_target u
  intro V o e
  apply isClosed_closure.mem_of_tendsto (travel_at T p z)
  exact eventually_of_mem (h V o e) fun _ b => subset_closure (b w)

theorem above_ideals :
    recursAbove T K ↔ ∀ L, Inside.minimalLeft L → ∃ p ∈ L, fitsAbove T p K K := by
  constructor
  · intro h M v
    let I := {V : Set X // IsOpen V ∧ K ⊆ V}
    let D (V : I) := {t : ℕ+ | MapsTo T^[t.val] K V.val}
    have f (F : Finset I) : ∃ q ∈ M, ∀ i ∈ F, D i ∈ q := by
      let V := ⋂ i ∈ F, (i : I).val
      have o : IsOpen V := isOpen_biInter_finset fun i _ => i.property.1
      have b : K ⊆ V := fun _ w => mem_iInter₂.mpr fun i _ => i.property.2 w
      obtain ⟨q,a,w⟩ := (often_ideals (A:={n | 0 < n ∧ MapsTo T^[n] K V})).mp (h _ o b) _ v
      refine ⟨q,a,fun i e => Filter.mem_of_superset w ?_⟩
      intro t j y z
      exact mem_iInter₂.mp (j.2 z) _ e
    obtain ⟨q,a,l⟩ := one_left v D f
    exact ⟨q,a,fun V o b => l ⟨V,o,b⟩⟩
  intro h V o w
  apply (often_ideals (A:={n | 0 < n ∧ MapsTo T^[n] K V})).mpr
  intro M l
  obtain ⟨p,b,u⟩ := h M l
  exact ⟨p,b,Filter.mem_of_superset (u _ o w) fun t a => ⟨t.property,a⟩⟩
end
end Lens

#print axioms Lens.above_point
#print axioms Lens.above_ideals
