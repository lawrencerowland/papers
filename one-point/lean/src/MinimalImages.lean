import BackwardStarts
/-! Feeble openness for compact minimal maps. The common bound on visits rules out arbitrarily long backward histories in the closed complement. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem fresh_image (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (a : U.Nonempty) : (T '' Uᶜ)ᶜ.Nonempty := by
  by_contra e
  have bad : ∀ x, ∃ y ∈ Uᶜ, T y = x := fun x => by
    by_contra b
    exact e ⟨x,b⟩
  have H : ∀ (n : ℕ) (x : X), ∃ y, T^[n] y = x ∧ ∀ i < n, T^[i] y ∉ U := by
    intro n
    induction n with
    | zero => exact fun x => ⟨x,rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ n ih =>
      intro x
      obtain ⟨z,l,rfl⟩ := bad x
      obtain ⟨y,h,d⟩ := ih z
      refine ⟨y,by rw [iterate_succ_apply',h],fun i j => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp j with u|rfl
      · exact d i u
      · rw [h]
        exact l
  obtain ⟨F,w⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ℕ => T^[i] ⁻¹' U) (fun i => o.preimage (c.iterate _))
    (by
      intro x _
      obtain ⟨i,_,b⟩ := m x U o a
      exact mem_iUnion.mpr ⟨i,b⟩)
  obtain ⟨y,_,l⟩ := H (F.sup id + 1) a.choose
  obtain ⟨i,b,h⟩ := mem_iUnion₂.mp (w (mem_univ y))
  have j : i ≤ F.sup id := Finset.le_sup (f:=id) b
  exact l i (by omega) h

theorem preimage_dense (c : Continuous T) (m : Minimal T) (h : Dense V) :
    Dense (T ⁻¹' V) := by
  apply dense_iff_inter_open.mpr
  intro U o a
  obtain ⟨y,s,g⟩ := dense_iff_inter_open.mp h _
    ((o.isClosed_compl.isCompact.image c).isClosed.isOpen_compl) (fresh_image c m o a)
  obtain ⟨x,_,e⟩ := power_onto c m (show 0 < 1 by decide) (power_start T y 1)
  have q : T x = y := e
  exact ⟨x,by by_contra v; exact s ⟨x,v,q⟩,show T x ∈ V by rw [q];exact g⟩

theorem free_interval (c : Continuous T) (m : Minimal T) (o : IsOpen V) (d : Dense V)
    (h : ℕ) : ∃ W, IsOpen W ∧ Dense W ∧ ∀ x ∈ W, ∀ i ≤ h, T^[i] x ∈ V := by
  induction h with
  | zero =>
    refine ⟨V,o,d,fun x g i a => ?_⟩
    rw [Nat.eq_zero_of_le_zero a]
    exact g
  | succ h ih =>
    obtain ⟨W,a,l,g⟩ := ih
    refine ⟨V ∩ T ⁻¹' W,o.inter (a.preimage c),?_,?_⟩
    · apply dense_iff_inter_open.mpr
      intro U b s
      obtain ⟨x,⟨v,u⟩,e⟩ := dense_iff_inter_open.mp (preimage_dense c m l) _
        (b.inter o) (dense_iff_inter_open.mp d _ b s)
      exact ⟨x,v,u,e⟩
    · rintro x ⟨v,u⟩ (_|i) k
      · exact v
      · exact g (T x) u i (Nat.le_of_succ_le_succ k)
end
end Lens

#print axioms Lens.fresh_image
#print axioms Lens.preimage_dense
#print axioms Lens.free_interval
