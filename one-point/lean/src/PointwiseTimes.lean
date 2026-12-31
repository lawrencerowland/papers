import UniversalImages
import Mathlib.Topology.Algebra.Semigroup
/-! The pointwise enveloping semigroup. Only one side of composition is continuous in general. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}

def envelope (T : X → X) := closure (range fun n : ℕ => T^[n])
def meetAt (T : X → X) (x y : X) := ∃ p ∈ envelope T, p x = p y
def separateOn (T : X → X) (K : Set X) := ∀ p ∈ envelope T, InjOn p K
def land (x : X) (K V : Set X) := {f : X → X | f x ∈ V ∧ MapsTo f K V}

theorem before_cont (p : X → X) : Continuous (fun f : X → X => f ∘ p) :=
  continuous_pi fun _ => continuous_apply _

theorem after_cont (c : Continuous p) : Continuous (fun f : X → X => p ∘ f) :=
  continuous_pi fun _ => c.comp (continuous_apply _)

theorem time_in (T : X → X) (n : ℕ) : T^[n] ∈ envelope T := subset_closure (mem_range_self _)
theorem envelope_closed (T : X → X) : IsClosed (envelope T) := isClosed_closure
theorem envelope_compact [CompactSpace X] (T : X → X) : IsCompact (envelope T) :=
  (envelope_closed T).isCompact

theorem time_after (c : Continuous T) (u : p ∈ envelope T) (n : ℕ) :
    T^[n] ∘ p ∈ envelope T := by
  apply closure_minimal _ (envelope_closed T) (image_closure_subset_closure_image
    (after_cont (c.iterate n)) (mem_image_of_mem _ u))
  rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
  exact subset_closure ⟨n+m,iterate_add _ _ _⟩

theorem composed (c : Continuous T) (b : q ∈ envelope T) (u : p ∈ envelope T) :
    q ∘ p ∈ envelope T := by
  apply closure_minimal _ (envelope_closed T) (image_closure_subset_closure_image
    (before_cont p) (mem_image_of_mem _ b))
  rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
  exact time_after c u m

theorem land_eq (x : X) (K V : Set X) :
    land x K V = (fun f : X → X => f x) ⁻¹' V ∩ ⋂ y ∈ K, (fun f : X → X => f y) ⁻¹' V := by
  ext f
  simp [land,MapsTo]

theorem land_closed (x : X) (K : Set X) (v : IsClosed V) : IsClosed (land x K V) := by
  rw [land_eq]
  exact (v.preimage (continuous_apply _)).inter
    (isClosed_biInter fun _ _ => v.preimage (continuous_apply _))

theorem land_open (x : X) (h : K.Finite) (v : IsOpen V) : IsOpen (land x K V) := by
  rw [land_eq]
  apply (v.preimage (continuous_apply _)).inter
  rw [←h.coe_toFinset,Finset.set_biInter_coe]
  exact isOpen_biInter_finset fun _ _ => v.preimage (continuous_apply _)

theorem land_in (x : X) (K : Set X) (v : U ⊆ V) : land x K U ⊆ land x K V :=
  fun _ b => ⟨v b.1, fun _ y => v (b.2 y)⟩
end
end Lens

#print axioms Lens.before_cont
#print axioms Lens.after_cont
#print axioms Lens.time_in
#print axioms Lens.envelope_closed
#print axioms Lens.envelope_compact
#print axioms Lens.time_after
#print axioms Lens.composed
#print axioms Lens.land_eq
#print axioms Lens.land_closed
#print axioms Lens.land_open
#print axioms Lens.land_in
