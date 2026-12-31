import OpenTargets
import ReturnFibre
/-! For a singleton the criterion is precisely syndetic proximality, expressed here with open neighbourhoods of the diagonal. -/
namespace Chorus
noncomputable section
open Set Blue Joint Function Classical Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} {K U V : Set X}

def nearPair (T : X → X) (x y : X) :=
  ∀ E : Set (X × X), IsOpen E → (∀ z : X, (z,z) ∈ E) →
    Often (fun t => 0 < t ∧ (T^[t] x,T^[t] y) ∈ E)

theorem singleton_forward {y : X} (q : carries T x {y}) : nearPair T x y := by
  intro E o s
  obtain ⟨V,W,r,u,h,j,l⟩ := generalized_tube_lemma isCompact_singleton isCompact_singleton o
    (show ({y} : Set X) ×ˢ {y} ⊆ E by
      rintro ⟨a,b⟩ ⟨e,f⟩
      change a = y at e
      change b = y at f
      subst a b
      exact s _)
  apply (q.2.2 _ (r.inter u) (subset_inter h j)).weaken
  exact fun _ e => ⟨e.1,l ⟨e.2.1.1,(e.2.2 _ (mem_singleton _)).2⟩⟩

theorem singleton_back [CompactSpace X] [T1Space X] {y : X}
    (c : Continuous T) (m : Minimal T) (q : nearPair T x y) : carries T x {y} := by
  refine ⟨isClosed_singleton,⟨_,mem_singleton _⟩,fun V o h => ?_⟩
  let F := fun n : ℕ => T^[n] ⁻¹' V
  have u (n : ℕ) : IsOpen (F n) := o.preimage (c.iterate _)
  have e : univ ⊆ ⋃ n : ℕ, F n := by
    intro z _
    obtain ⟨n,_,g⟩ := m z V o ⟨y,h (mem_singleton _)⟩
    exact mem_iUnion.mpr ⟨n,g⟩
  obtain ⟨s,p⟩ := isCompact_univ.elim_finite_subcover F u e
  let E := ⋃ i ∈ s, F i ×ˢ F i
  have r : IsOpen E := isOpen_iUnion fun i => isOpen_iUnion fun _ => (u i).prod (u i)
  have d (z : X) : (z,z) ∈ E := by
    obtain ⟨i,l,b⟩ := mem_iUnion₂.mp (p (mem_univ z))
    exact mem_iUnion₂.mpr ⟨i,l,b,b⟩
  obtain ⟨n,a⟩ := q E r d
  refine ⟨n+s.sup id,fun i => ?_⟩
  obtain ⟨t,l,j,w,k⟩ := a i
  obtain ⟨b,f,g,v⟩ := mem_iUnion₂.mp k
  have u : b ≤ s.sup id := Finset.le_sup (f:=id) f
  refine ⟨b+t,by omega,by omega,by omega,by rw [iterate_add_apply];exact g,?_⟩
  rintro _ rfl
  rw [iterate_add_apply]
  exact v

theorem singleton [CompactSpace X] [T1Space X] {y : X}
    (c : Continuous T) (m : Minimal T) : carries T x {y} ↔ nearPair T x y :=
  ⟨singleton_forward,singleton_back c m⟩

end
end Chorus

#print axioms Chorus.singleton_forward
#print axioms Chorus.singleton_back
#print axioms Chorus.singleton
