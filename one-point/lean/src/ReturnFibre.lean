import AllCarried
/-! The set of all limits when the second point returns. Only positive return times are used. -/
namespace Chorus
noncomputable section
open Set Blue Joint Function Classical Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} {K U V : Set X}
variable {Y : Type} [TopologicalSpace Y] {S : Y → Y} {y : Y}
abbrev Around (y : Y) := {U : Set Y // IsOpen U ∧ y ∈ U}

def traceAt (T : X → X) (x : X) (S : Y → Y) (y : Y) (W : Set Y) :=
  closure {v : X | ∃ n : ℕ, 0 < n ∧ S^[n] y ∈ W ∧ T^[n] x = v}

def fibre (T : X → X) (x : X) (S : Y → Y) (y : Y) :=
   ⋂ W : Around y, traceAt T x S y W.val

theorem contained (c : IsClosed U) (W : Around y)
    (h : ∀ n : ℕ, 0 < n → S^[n] y ∈ W.val → T^[n] x ∈ U) :
    fibre T x S y ⊆ U := by
  refine (iInter_subset _ W).trans (closure_minimal ?_ c)
  rintro _ ⟨n,g,q,rfl⟩
  exact h n g q

theorem shrink [CompactSpace X] (o : IsOpen V) (v : fibre T x S y ⊆ V) :
    ∃ W : Around y, traceAt T x S y W.val ⊆ V := by
  by_contra e
  have b : (Vᶜ ∩ fibre T x S y).Nonempty := by
    apply o.isClosed_compl.isCompact.inter_iInter_nonempty _ (fun _ => isClosed_closure)
    intro I
    let U := ⋂ j ∈ I, j.val
    have p : IsOpen U := isOpen_biInter_finset fun j _ => j.property.1
    have l : y ∈ U := mem_iInter₂.mpr fun j _ => j.property.2
    have r : ¬traceAt T x S y U ⊆ V := fun a => e ⟨⟨U,p,l⟩,a⟩
    obtain ⟨z,m,q⟩ := not_subset.mp r
    refine ⟨z,q,mem_iInter₂.mpr fun j d => ?_⟩
    refine closure_mono ?_ m
    rintro _ ⟨n,f,g,rfl⟩
    exact ⟨n,f,mem_iInter₂.mp g j d,rfl⟩
  obtain ⟨_,m,h⟩ := b
  exact m (v h)

theorem solid [CompactSpace X] [CompactSpace Y] (c : Continuous T) (r : Continuous S)
    (g : Minimal S) (x : X) (y : Y) : carries T x (fibre T x S y) := by
  refine ⟨isClosed_iInter fun _ => isClosed_closure,?_,?_⟩
  · by_contra e
    have a : fibre T x S y ⊆ ∅ := fun u b => (e ⟨u,b⟩).elim
    obtain ⟨W,h⟩ := shrink isOpen_empty a
    obtain ⟨n,m,z⟩ := g y W.val W.property.1 ⟨y,W.property.2⟩
    exact h (subset_closure (show T^[n] x ∈ _ from ⟨n,m,z,rfl⟩))
  · intro V o v
    obtain ⟨W,h⟩ := shrink o v
    apply (bounded g r y W.property.1 ⟨y,W.property.2⟩).weaken
    rintro t ⟨p,a⟩
    refine ⟨p,h (subset_closure ⟨t,p,a,rfl⟩),?_⟩
    have l : IsClosed (T^[t] ⁻¹' traceAt T x S y W.val) :=
      isClosed_closure.preimage (c.iterate t)
    have u := contained (S:=S) (y:=y) (x:=x) (T:=T) l
      ⟨_,W.property.1.preimage (r.iterate t),a⟩ (by
        intro n b q
        apply subset_closure
        exact ⟨t+n,by omega,by rw [iterate_add_apply];exact q,
          by rw [iterate_add_apply]⟩)
    exact fun _ k => h (u k)

theorem required [CompactSpace X] (c : Continuous T) (q : IsClosed U)
    (d : Diary T x U ∈ central) : found T x U := by
  obtain ⟨Y,t,b,_,S,r,g,y,W,v,a,e⟩ := d
  exact ⟨_,contained q ⟨W,v,a⟩ (fun n p h => (e n p h).2),solid c r g x y⟩

theorem target [CompactSpace X] (c : Continuous T) (o : IsClopen U) :
    Diary T x U ∈ central ↔ found T x U :=
  ⟨required c o.1,enough c o.2⟩

end
end Chorus

#print axioms Chorus.contained
#print axioms Chorus.shrink
#print axioms Chorus.solid
#print axioms Chorus.required
#print axioms Chorus.target
