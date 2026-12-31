import Submachine
/-! Clopen questions over the same open question cannot differ on a recurrent pair over one point. This gives proximal fibres when the questions and their translates distinguish positions in each fibre. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus

def resolvesOpen (f : X → Y) (D : Set Y) (U : Set X) :=
  IsClopen U ∧ f ⁻¹' D ⊆ U ∧ U ⊆ f ⁻¹' closure D

theorem same_under_limit (a : Continuous f) (w : Semiconj f T S)
    (u : p ∈ envelope T) (b : f x = f y) : f (p x) = f (p y) := by
  have v : envelope T ⊆ {q | f (q x) = f (q y)} := by
    apply closure_minimal _ (isClosed_eq (a.comp (continuous_apply x)) (a.comp (continuous_apply y)))
    rintro _ ⟨n,rfl⟩
    exact (w.iterate_right n x).trans ((congrArg S^[n] b).trans (w.iterate_right n y).symm)
  exact v u

theorem frequent_pair (c : Continuous T) {I : Set (X → X)} (h : leftPiece T I)
    (l : ∀ J, leftPiece T J → J ⊆ I → J = I) (u : p ∈ I)
    {V : Set (X × X)} (o : IsOpen V) (d : (p x,p y) ∈ V) :
    Often fun t => 0 < t ∧ (T^[t] (p x),T^[t] (p y)) ∈ V := by
  let C : Set (X → X) := {q | (q (p x),q (p y)) ∈ V}
  have b : IsOpen C := o.preimage ((continuous_apply (p x)).prod_mk (continuous_apply (p y)))
  apply bounded_correction c b
  intro q a
  obtain ⟨r,v,f₀⟩ := left_recover c h l (h.2.2.2 q a p u) u
  have g (z : X) : r (q (p z)) = p z := congrFun f₀ z
  exact ⟨_,v,show (r (q (p x)),r (q (p y))) ∈ V by rw [g,g];exact d⟩

theorem bit_matches (c : Continuous T) (s : Continuous S) (m : Minimal S)
    (w : Semiconj f T S) (o : IsOpen D) (h : resolvesOpen f D U)
    (e : f x = f y) (r : ∀ V, IsOpen V → (x,y) ∈ V →
      Often (fun t => 0 < t ∧ (T^[t] x,T^[t] y) ∈ V)) (n : ℕ) :
    T^[n] x ∈ U → T^[n] y ∈ U := by
  intro b
  by_contra d
  let W := (T^[n] ⁻¹' U) ×ˢ (T^[n] ⁻¹' Uᶜ)
  have g : IsOpen W := (h.1.2.preimage (c.iterate n)).prod
    (h.1.1.isOpen_compl.preimage (c.iterate n))
  apply frontier_scarce s m o (S^[n] (f x))
  apply often_ps
  apply (r W g ⟨b,d⟩).weaken
  rintro t ⟨j,q,z⟩
  have a : S^[n] (S^[t] (f x)) ∈ closure D := by
    rw [← w.iterate_right t,← w.iterate_right n]
    exact h.2.2 q
  have k : S^[n] (S^[t] (f x)) ∉ D := by
    rw [e,← w.iterate_right t,← w.iterate_right n]
    exact fun u => z (h.2.1 u)
  refine ⟨j,?_⟩
  rw [o.frontier_eq,← iterate_add_apply,Nat.add_comm,iterate_add_apply]
  exact ⟨a,k⟩
end
end Lens

#print axioms Lens.same_under_limit
#print axioms Lens.frequent_pair
#print axioms Lens.bit_matches
