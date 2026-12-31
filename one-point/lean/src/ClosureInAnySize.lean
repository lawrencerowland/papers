import AlgebraicTarget
import PositiveLimits
import DateBands
/-! The open-set formulation allows arbitrary compact spaces. Even this gives a positive return witness in a compact metric system. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
universe u

theorem closure_witness {X : Type u} [TopologicalSpace X] [CompactSpace X] {T : X → X}
    {x : X} {U : Set X} (c : Continuous T) (a : Minimal T) (o : IsOpen U)
    (w : x ∈ closure U) : Diary T x U ∈ central := by
  let S := Diary T x U
  refine seed_central (S:=insert 0 S) ?_ (mem_insert _ _) (fun _ b h =>
    (mem_insert_iff.mp b).resolve_left h.ne')
  intro k
  let I := (Finset.range k).filter (fun i => i ∈ S)
  let V := ⋂ i ∈ I, T^[i] ⁻¹' U
  have v : IsOpen V := isOpen_biInter_finset fun i _ => o.preimage (c.iterate i)
  have b : x ∈ V := mem_iInter₂.mpr fun i d => (Finset.mem_filter.mp d).2.2
  apply (bounded a c x (v.inter o) (mem_closure_iff.mp w _ v b)).weaken
  rintro t ⟨p,h,f⟩ i m (rfl|g)
  · exact Or.inr ⟨p,f⟩
  right
  refine ⟨by omega,?_⟩
  rw [Nat.add_comm,iterate_add_apply]
  exact mem_iInter₂.mp h _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr m,g⟩)

theorem closure_to_returns {A : Dates} (w : Inside.RightSide.veryStrong.{u} (positiveDates A)) :
    A ∈ central := by
  obtain ⟨X,l,k,T,c,a,x,U,o,b,h⟩ := w
  obtain ⟨Y,i,j,r,f,d,m,y,V,p,v,g⟩ :=
    closure_witness c (Inside.RightSide.dense_orbit c a) o b
  exact ⟨Y,i,j,r,f,d,m,y,V,p,v,fun t e u => h ⟨t,e⟩ (g t e u).2⟩

theorem closure_equiv (A : Dates) :
    Inside.RightSide.veryStrong.{0} (positiveDates A) ↔ A ∈ central := by
  refine ⟨closure_to_returns,?_⟩
  rintro ⟨X,l,k,_,T,c,a,x,U,o,b,h⟩
  refine ⟨X,l,k,T,c,?_,x,U,o,subset_closure b,fun t => h _ t.property⟩
  rintro F f ⟨z,m⟩ r
  apply eq_univ_of_forall
  intro y
  by_contra g
  obtain ⟨t,_,v⟩ := a z _ f.isOpen_compl ⟨y,g⟩
  exact v (r.iterate t m)
end
end Lens

#print axioms Lens.closure_witness
#print axioms Lens.closure_to_returns
#print axioms Lens.closure_equiv
