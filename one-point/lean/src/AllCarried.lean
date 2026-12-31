import Prescribed
/-! Positive simultaneous returns of a point and a closed set. The set need not contain the point. -/
namespace Chorus
noncomputable section
open Set Blue Joint Function Classical Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} {K U V : Set X}

def move (T : X → X) (x : X) (K V : Set X) : Dates :=
  {n | 0 < n ∧ T^[n] x ∈ V ∧ ∀ y ∈ K, T^[n] y ∈ V}

def carries (T : X → X) (x : X) (K : Set X) : Prop :=
  IsClosed K ∧ K.Nonempty ∧ ∀ V : Set X, IsOpen V → K ⊆ V → Often (fun n => n ∈ move T x K V)

def found (T : X → X) (x : X) (U : Set X) :=
  ∃ K ⊆ U, carries T x K

theorem copies (c : Continuous T) (h : carries T x K) (o : IsOpen U) (g : K ⊆ U) :
    positive (insert 0 (move T x K U)) := by
  intro L
  let I := (Finset.range L).filter (fun i => i ∈ move T x K U)
  let V := U ∩ ⋂ i ∈ I, T^[i] ⁻¹' U
  have a : IsOpen V := o.inter (isOpen_biInter_finset fun i _ => o.preimage (c.iterate i))
  have s : K ⊆ V := fun y u => ⟨g u,mem_iInter₂.mpr fun i b =>
    (Finset.mem_filter.mp b).2.2.2 y u⟩
  apply (h.2.2 _ a s).weaken
  rintro t ⟨b,m,w⟩ i l (rfl|q)
  · exact Or.inr ⟨b,m.1,fun y r => (w y r).1⟩
  have p : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,q⟩
  right
  rw [Nat.add_comm]
  exact ⟨by omega,by rw [iterate_add_apply];exact mem_iInter₂.mp m.2 i p,
    fun y r => by rw [iterate_add_apply];exact mem_iInter₂.mp (w y r).2 i p⟩

theorem multiples (c : Continuous T) (h : carries T x K) (o : IsOpen U) (g : K ⊆ U)
    {d : ℕ} (p : 0 < d) : Often (fun t => d ∣ t ∧ t ∈ move T x K U) := by
  obtain ⟨m,r⟩ := (positive_power (copies c h o g)) d p 1
  refine ⟨m+1,fun n => ?_⟩
  obtain ⟨t,a,b,f,z⟩ := r (n+1)
  have u := z 0 Nat.zero_lt_one (mem_insert _ _)
  have l : t ∈ insert 0 (move T x K U) := u
  exact ⟨t,by omega,by omega,f,l.resolve_left (by omega)⟩

theorem enough (c : Continuous T) (o : IsOpen U) (z : found T x U) :
    Diary T x U ∈ central := by
  obtain ⟨K,g,h⟩ := z
  obtain ⟨w,u,a,b⟩ := (positive_power (copies c h o g)).keep 0
  have j : w 0 = true := (b _ le_rfl).mpr (mem_insert _ _)
  obtain ⟨Y,t,k,m,S,v,l,y,V,f,d,e⟩ := Orbit.positive u j
  refine ⟨Y,t,k,m,S,v,l,y,V,f,d,fun i p q => ?_⟩
  have r : i ∈ move T x K U := (a _ (e _ p q).2).resolve_left (Nat.ne_of_gt p)
  exact ⟨p,r.2.1⟩

end
end Chorus

#print axioms Chorus.copies
#print axioms Chorus.multiples
#print axioms Chorus.enough
