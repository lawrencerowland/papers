import ShapeOrbit
/-! A least entering plan missing the start has empty interior. Each individual point also has empty interior as a constraint on its moving copies. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {T : X → X} {S : Y → Y} {x a : X} {y b : Y} {U V K : Set X} {W : Set Y}
variable {R D : Set (X × Y)} {p : Inside.Beta} {n : ℕ}

theorem copy_sections (c : Continuous T) (m : Minimal T) (r : Continuous S)
    (g : Minimal S) (h : leastEntry T x K U) (u : x ∉ K) (d : IsClosed D)
    (e : ∀ n : ℕ, overAt D (S^[n] y) = T^[n] '' K) (j : jointEntry T x K U S y) :
    Dense Kᶜ ∧ ∀ a, Dense {b : Y | (a,b) ∉ D} := by
  let A := pairTrace T x S y
  have l : IsClosed A := isClosed_closure
  have b : (x,y) ∉ D := by
    intro w
    change x ∈ overAt D (S^[0] y) at w
    rw [e,iterate_zero,image_id] at w
    exact u w
  have v : Dense Aᶜ := trace_with_marks c m r g d b h.1 (by
    intro n z t
    change T^[n] z ∈ overAt D (S^[n] y)
    rw [e]
    exact mem_image_of_mem _ t)
  have k := joint_section c r h j
  constructor
  · have q : Dense (Prod.swap ⁻¹' A)ᶜ := by
      apply dense_iff_inter_open.mpr
      rintro W o ⟨⟨z,a⟩,s⟩
      obtain ⟨⟨b,w⟩,t,f⟩ := v.exists_mem_open (o.preimage continuous_swap) ⟨(a,z),s⟩
      exact ⟨(w,b),f,t⟩
    have w := thin_sections g c m (l.preimage continuous_swap) q
      (fun n _ _ h => pair_move c r n h) y
    apply dense_iff_inter_open.mpr
    intro P o t
    obtain ⟨a,f,b⟩ := w.exists_mem_open o t
    exact ⟨a,b,fun u => f (k u)⟩
  intro a
  have w := thin_sections m r g l v (fun n _ _ h => pair_move c r n h) a
  apply dense_iff_inter_open.mpr
  rintro W o t
  obtain ⟨z,i,f⟩ := w.exists_mem_open o t
  have q : IsOpen {b : Y | (a,b) ∉ A} := l.isOpen_compl.preimage
    (continuous_const.prod_mk continuous_id)
  obtain ⟨n,_,s,p⟩ := g y _ (o.inter q) ⟨z,f,i⟩
  refine ⟨_,s,fun h => p ?_⟩
  change a ∈ overAt D (S^[n] y) at h
  rw [e] at h
  obtain ⟨b,j,rfl⟩ := h
  exact pair_move c r n (k j)
end
end Lens

#print axioms Lens.copy_sections
