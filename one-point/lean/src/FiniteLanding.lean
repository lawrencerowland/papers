import IdempotentLanding
/-! For a finite plan the test by pointwise limits is also sufficient. Post-composing by any limiting map taking the plan into itself yields a subplan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem bounded_correction (c : Continuous T) {D : Set (X → X)} (o : IsOpen D)
    (a : ∀ p ∈ envelope T, ∃ q ∈ envelope T, q ∘ p ∈ D) :
    Often (fun n => 0 < n ∧ T^[n] ∈ D) := by
  let V := fun n : ℕ => (fun f : X → X => T^[n] ∘ f) ⁻¹' D
  have b : envelope T ⊆ ⋃ n, V n := by
    intro p v
    obtain ⟨q,g,e⟩ := a p v
    obtain ⟨_,l,n,rfl⟩ := mem_closure_iff.mp g _ (o.preimage (before_cont p)) e
    exact mem_iUnion.mpr ⟨n,l⟩
  obtain ⟨F,w⟩ := (envelope_compact T).elim_finite_subcover V
    (fun n => o.preimage (after_cont (c.iterate n))) b
  refine ⟨F.sup id+1,fun i => ?_⟩
  obtain ⟨n,l,v⟩ := mem_iUnion₂.mp (w (time_in T (i+1)))
  have u : n ≤ F.sup id := Finset.le_sup (f:=id) l
  exact ⟨n+(i+1),by omega,by omega,by omega,by rw [iterate_add];exact v⟩

theorem finite_landing (c : Continuous T) (f : K.Finite) :
    Chorus.carries T x K ↔ ∀ p ∈ envelope T, ∃ q ∈ envelope T, q ∘ p ∈ land x K K := by
  refine ⟨fun h _ s => exact_land c h s,fun b => ?_⟩
  obtain ⟨q,_,d⟩ := b _ (time_in T 0)
  refine ⟨f.isClosed,⟨_,d.1⟩,fun V o w => ?_⟩
  have l (p) (v : p ∈ envelope T) : ∃ q ∈ envelope T, q ∘ p ∈ land x K V := by
    obtain ⟨q,u,g⟩ := b p v
    exact ⟨q,u,land_in _ _ w g⟩
  exact (bounded_correction c (land_open x f o) l).weaken fun _ e => ⟨e.1,e.2.1,fun _ y => e.2.2 y⟩

theorem finite_project (c : Continuous T) (h : Chorus.carries T x K) (s : p ∈ envelope T)
    (w : MapsTo p K K) (f : (p '' K).Finite) : Chorus.carries T x (p '' K) := by
  apply (finite_landing c f).mpr
  intro r d
  obtain ⟨q,b,l⟩ := exact_land c h d
  refine ⟨_,composed c s b,mem_image_of_mem _ l.1,?_⟩
  rintro _ ⟨x,e,rfl⟩
  exact mem_image_of_mem _ (l.2 (w e))
end
end Lens

#print axioms Lens.bounded_correction
#print axioms Lens.finite_landing
#print axioms Lens.finite_project
