import BoundaryCost
/-! A minimal compact subsystem inside a nonempty closed invariant set, and pointwise visits from a minimal orbit. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus

theorem envelope_hit (m : Minimal T) (x y : X) : ∃ p ∈ envelope T, p x = y := by
  have e := (envelope_compact T).image (continuous_apply x)
  suffices y ∈ (fun q : X → X => q x) '' envelope T from this
  rw [← e.isClosed.closure_eq]
  apply mem_closure_iff.mpr
  intro U o g
  obtain ⟨n,_,k⟩ := m x _ o ⟨y,g⟩
  exact ⟨_,k,_,time_in T n,rfl⟩

theorem envelope_forward {f : Y → X} (m : Minimal T) (a : Continuous f)
    (w : Semiconj f S T) (x : Y) (y : X) :
    ∃ p ∈ envelope S, f (p x) = y := by
  obtain ⟨q,b,h⟩ := envelope_hit m (f x) y
  obtain ⟨p,l,q'⟩ := pair_image (T:=T) (S:=S) (continuous_apply (f x))
    (a.comp (continuous_apply x)) (fun n => (w.iterate_right n x).symm) b
  exact ⟨p,l,q'.trans h⟩

theorem inside_envelope (h : IsClosed K) (v : MapsTo T K K) (u : x ∈ K)
    (w : p ∈ envelope T) : p x ∈ K := by
  have a : envelope T ⊆ (fun q : X → X => q x) ⁻¹' K := by
    apply closure_minimal _ (h.preimage (continuous_apply _))
    rintro _ ⟨n,rfl⟩
    exact (v.iterate n) u
  exact a w

theorem minimal_part (c : Continuous T) (h : IsClosed K) (v : MapsTo T K K)
    (b : K.Nonempty) :
    ∃ J ⊆ K, IsClosed J ∧ J.Nonempty ∧ ∃ w : MapsTo T J J, Minimal (restrict w) := by
  obtain ⟨x,g⟩ := b
  obtain ⟨I,d,l⟩ := smallest_piece c
  let J := (fun p => p x) '' I
  have a : J ⊆ K := by
    rintro _ ⟨p,s,rfl⟩
    exact inside_envelope h v g (d.1 s)
  have r : MapsTo T J J := by
    rintro _ ⟨p,s,rfl⟩
    exact ⟨_,d.2.2.2 _ (time_in T 1) _ s,rfl⟩
  refine ⟨J,a,(d.2.1.isCompact.image (continuous_apply _)).isClosed,d.2.2.1.image _,r,?_⟩
  rintro y U o ⟨z,k⟩
  obtain ⟨V,e,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨p,s,t⟩ := y.property
  obtain ⟨q,u,f⟩ := z.property
  obtain ⟨b,a',l'⟩ := left_recover c d l (d.2.2.2 _ (time_in T 1) _ s) u
  have j : b (T y.val) ∈ V := by
    rw [← t]
    have w : b (T (p x)) = q x := congrFun l' x
    change q x = z.val at f
    rw [w,f]
    exact k
  obtain ⟨_,w,n,rfl⟩ := mem_closure_iff.mp a' _
    (e.preimage (continuous_apply (T y.val))) j
  refine ⟨n+1,by omega,?_⟩
  rw [mem_preimage,(subtype_map r).iterate_right,iterate_succ_apply]
  exact w
end
end Lens

#print axioms Lens.envelope_hit
#print axioms Lens.envelope_forward
#print axioms Lens.inside_envelope
#print axioms Lens.minimal_part
