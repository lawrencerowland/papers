import CountableTwins
/-! In a finite plan, a proximal pair allows one of the pair to be removed. In a pairwise distal plan exactly the marks proximal to the start are indispensable. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem thin_to (c : Continuous T) (h : Chorus.carries T x K) (s : p ∈ envelope T)
    (l : J ⊆ K) (w : MapsTo p K J) (f : J.Finite) : Chorus.carries T x J := by
  apply (finite_landing c f).mpr
  intro r d
  obtain ⟨q,b,e⟩ := exact_land c h d
  exact ⟨_,composed c s b,w e.1,fun _ j => w (e.2 (l j))⟩

theorem drop_unfixed (c : Continuous T) (f : K.Finite) (h : Chorus.carries T x K)
    (s : p ∈ envelope T) (w : MapsTo p K K) (a : p ∘ p = p)
    (u : p y ≠ y) : Chorus.carries T x (K \ {y}) := by
  have l : K \ {y} ⊆ K := diff_subset _ _
  apply thin_to c h s l _ (f.subset l)
  intro z e
  refine ⟨w e,fun b => ?_⟩
  rw [mem_singleton_iff] at b
  rw [← b] at u
  exact u (congrFun a z)

theorem delete_either (c : Continuous T) (f : K.Finite) (h : Chorus.carries T x K)
    (d : y ≠ z) (b : meetAt T y z) :
    Chorus.carries T x (K \ {y}) ∨ Chorus.carries T x (K \ {z}) := by
  obtain ⟨p,r,e⟩ := b
  obtain ⟨q,s,v,l⟩ := landing_idem c h r
  by_cases a : (q ∘ p) y = y
  · right
    exact drop_unfixed c f h (composed c s r) v.2 l
      (fun j => d (a.symm.trans ((congrArg q e).trans j)))
  · exact Or.inl (drop_unfixed c f h (composed c s r) v.2 l a)

theorem distal_subplans (c : Continuous T) (f : K.Finite) (h : Chorus.carries T x K)
    (d : separateOn T K) (l : J ⊆ K) :
    Chorus.carries T x J ↔ ∀ y ∈ K, meetAt T x y → y ∈ J := by
  constructor
  · intro g y u v
    obtain ⟨z,a,p,s,_,q,r⟩ := meet_fixed c g v
    exact (d p s u (l a) (q.trans r.symm)).symm ▸ a
  · intro g
    apply (finite_landing c (f.subset l)).mpr
    intro p r
    obtain ⟨q,s,b,e⟩ := landing_idem c h r
    have w := composed c s r
    refine ⟨q,s,g _ b.1 ⟨_,w,(congrFun e x).symm⟩,?_⟩
    intro y a
    have v := d _ w (b.2 (l a)) (l a) (congrFun e y)
    rwa [v]

theorem delete_test (c : Continuous T) (f : K.Finite) (h : Chorus.carries T x K) :
    irredundant T x K ↔ ∀ y ∈ K, ¬Chorus.carries T x (K \ {y}) := by
  constructor
  · intro v y b e
    have q := v.2 _ (diff_subset _ _) e
    have d : y ∈ K \ {y} := q.symm ▸ b
    exact d.2 (mem_singleton _)
  · intro w
    have d : separateOn T K := by
      intro p v y a z b e
      by_contra g
      exact (delete_either c f h g ⟨p,v,e⟩).elim (w y a) (w z b)
    refine essential_by_pairs c h (fun y a => ?_) d
    by_contra b
    apply w y a
    apply (distal_subplans c f h d (diff_subset _ _)).mpr
    exact fun z l q => ⟨l,fun r => b ((mem_singleton_iff.mp r) ▸ q)⟩
end
end Lens

#print axioms Lens.thin_to
#print axioms Lens.drop_unfixed
#print axioms Lens.delete_either
#print axioms Lens.distal_subplans
#print axioms Lens.delete_test
