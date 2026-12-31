import SparsePair
/-! In a product of minimal machines every section of a closed nowhere dense invariant set is nowhere dense. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {T : X → X} {S : Y → Y} {x a : X} {y b : Y} {U V K : Set X} {W : Set Y}
variable {R D : Set (X × Y)} {p : Inside.Beta} {n : ℕ}

theorem second_preimage_dense (r : Continuous S) (g : Minimal S) (q : Dense D) :
    Dense ((fun z : X × Y => (z.1,S z.2)) ⁻¹' D) := by
  apply dense_iff_inter_open.mpr
  rintro A o ⟨⟨a,b⟩,l⟩
  obtain ⟨P,Q,s,k,j,i,e⟩ := isOpen_prod_iff.mp o a b l
  obtain ⟨⟨x,y⟩,v,t,h⟩ := q.exists_mem_open
    (s.prod (k.isClosed_compl.isCompact.image r).isClosed.isOpen_compl)
    ((show P.Nonempty from ⟨a,j⟩).prod (fresh_image r g k ⟨b,i⟩))
  obtain ⟨z,_,w⟩ := power_onto r g (show 0 < 1 by decide) (power_start S y 1)
  have u : S z = y := w
  exact ⟨(x,z),e ⟨t,by by_contra b;exact h ⟨z,b,u⟩⟩,show (x,S z) ∈ D by rw [u];exact v⟩

theorem free_rectangle (r : Continuous S) (g : Minimal S)
    (o : IsOpen D) (q : Dense D) (h : ℕ) :
    ∃ E : Set (X × Y), IsOpen E ∧ Dense E ∧ ∀ x y, (x,y) ∈ E → ∀ i ≤ h, (x,S^[i] y) ∈ D := by
  induction h with
  | zero =>
    exact ⟨D,o,q,fun x y v i d => by rw [Nat.eq_zero_of_le_zero d];exact v⟩
  | succ h ih =>
    obtain ⟨E,k,j,b⟩ := ih
    refine ⟨_,o.inter (k.preimage (continuous_id.prod_map r)),
      q.inter_of_isOpen_left (second_preimage_dense r g j) o,?_⟩
    rintro x y ⟨a,l⟩ (_|i) t
    · exact a
    exact b x (S y) l i (Nat.le_of_succ_le_succ t)

theorem thin_sections (m : Minimal T) (r : Continuous S) (g : Minimal S)
    (d : IsClosed R) (q : Dense Rᶜ)
    (h : ∀ n : ℕ, ∀ a b, (a,b) ∈ R → (T^[n] a,S^[n] b) ∈ R) (a : X) :
    Dense {b : Y | (a,b) ∉ R} := by
  apply dense_iff_inter_open.mpr
  rintro W o ⟨b,t⟩
  obtain ⟨F,v⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ℕ => S^[i] ⁻¹' W) (fun i => o.preimage (r.iterate _))
    (by
      intro y _
      obtain ⟨i,_,k⟩ := g y W o ⟨b,t⟩
      exact mem_iUnion.mpr ⟨i,k⟩)
  obtain ⟨E,s,l,e⟩ := free_rectangle r g d.isOpen_compl q (F.sup id)
  obtain ⟨⟨x,y⟩,w,_⟩ := l.exists_mem_open isOpen_univ ⟨(a,b),mem_univ _⟩
  obtain ⟨n,p,u⟩ := m a _ (s.preimage (continuous_id.prod_mk (continuous_const (y:=y)))) ⟨x,w⟩
  obtain ⟨z,_,rfl⟩ := power_onto r g p (power_start S y n)
  obtain ⟨i,j,k⟩ := mem_iUnion₂.mp (v (mem_univ z))
  refine ⟨_,k,fun f => e _ _ u i (Finset.le_sup (f:=id) j) ?_⟩
  rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply]
  exact h n a (S^[i] z) f
end
end Lens

#print axioms Lens.second_preimage_dense
#print axioms Lens.free_rectangle
#print axioms Lens.thin_sections
