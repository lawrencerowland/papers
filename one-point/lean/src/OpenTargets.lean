import AllCarried
/-! Open sets only, in the original system. At each time t the smaller open set can be taken exactly t places further down the list. -/
namespace Chorus
noncomputable section
open Set Blue Joint Function Classical Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} {K U V : Set X}

def route (T : X → X) (x : X) (V : ℕ → Set X) (i : ℕ) : Dates :=
  {t | 0 < t ∧ T^[t] x ∈ V i ∧ MapsTo (T^[t]) (V (t+i)) (V i)}

def nested (T : X → X) (x : X) (U : Set X) :=
  ∃ V : ℕ → Set X, V 0 = U ∧ Antitone V ∧ (∀ i, IsOpen (V i)) ∧
    ∀ i, Often (fun t => t ∈ route T x V i)

def enters (T : X → X) (x : X) (W : ℕ → Set X) (i : ℕ) : Dates :=
  {t | 0 < t ∧ T^[t] x ∈ W i ∧ ∃ n, MapsTo (T^[t]) (W n) (W i)}

theorem routes {W : ℕ → Set X} (a : Antitone W) (r : ∀ i, Often (fun t => t ∈ enters T x W i)) :
    positive (insert 0 (enters T x W 0)) := by
  intro L
  have h (j : ℕ) : ∃ n, j ∈ enters T x W 0 → MapsTo (T^[j]) (W n) (W 0) := by
    by_cases b : j ∈ enters T x W 0
    · obtain ⟨n,u⟩ := b.2.2
      exact ⟨n,fun _ => u⟩
    · exact ⟨0,fun q => (b q).elim⟩
  choose f g using h
  let N := (Finset.range L).sup f
  apply (r N).weaken
  rintro t ⟨p,e,i,m⟩ j q (rfl|b)
  · exact Or.inr ⟨p,a (Nat.zero_le _) e,i,fun _ z => a (Nat.zero_le _) (m z)⟩
  have u : f j ≤ N := Finset.le_sup (f:=f) (Finset.mem_range.mpr q)
  right
  rw [Nat.add_comm]
  refine ⟨by omega,?_,i,?_⟩
  · rw [iterate_add_apply]
    exact g j b (a u e)
  · intro y d
    rw [iterate_add_apply]
    exact g j b (a u (m d))

theorem open_weak {W : ℕ → Set X} (a : Antitone W)
    (h : ∀ i, Often (fun t => t ∈ enters T x W i)) : Diary T x (W 0) ∈ central := by
  obtain ⟨w,u,v,b⟩ := (positive_power (routes a h)).keep 0
  have j : w 0 = true := (b _ le_rfl).mpr (mem_insert _ _)
  obtain ⟨Y,t,k,m,S,p,l,y,V,f,d,e⟩ := Orbit.positive u j
  refine ⟨Y,t,k,m,S,p,l,y,V,f,d,fun i z s => ?_⟩
  have r : i ∈ enters T x W 0 := (v _ (e _ z s).2).resolve_left (Nat.ne_of_gt z)
  exact ⟨z,r.2.1⟩

theorem open_sufficient (q : nested T x U) : Diary T x U ∈ central := by
  obtain ⟨W,rfl,a,_,h⟩ := q
  exact open_weak a fun i => (h i).weaken fun t s => ⟨s.1,s.2.1,t+i,s.2.2⟩

theorem open_necessary (c : Continuous T) (o : IsOpen U) (q : Diary T x U ∈ central) :
    nested T x U := by
  obtain ⟨Y,_,_,_,S,r,g,y,P,v,a,e⟩ := q
  let F := fun n : ℕ => (Finset.range (n+1)).filter (fun j => S^[j] y ∈ P)
  have h (j n : ℕ) : j ∈ F n ↔ j ≤ n ∧ S^[j] y ∈ P := by
    simp [F,Nat.lt_succ_iff]
  have z (n : ℕ) : 0 ∈ F n := (h _ _).mpr ⟨Nat.zero_le n,a⟩
  let W := fun n => ⋂ j ∈ F n, T^[j] ⁻¹' U
  refine ⟨W,?_,?_,fun n => isOpen_biInter_finset fun j _ => o.preimage (c.iterate j),?_⟩
  · ext x
    exact ⟨fun b => mem_iInter₂.mp b 0 (z 0),fun b => mem_iInter₂.mpr fun j l =>
      by rw [Nat.eq_zero_of_le_zero ((h j _).mp l).1];exact b⟩
  · intro i j l x b
    exact mem_iInter₂.mpr fun k u => mem_iInter₂.mp b k ((h _ _).mpr
      (And.imp_left (fun s => le_trans s l) ((h _ _).mp u)))
  · intro i
    let L := ⋂ j ∈ F i, S^[j] ⁻¹' P
    have l : IsOpen L := isOpen_biInter_finset fun j _ => v.preimage (r.iterate _)
    have s : y ∈ L := mem_iInter₂.mpr fun j w => ((h _ _).mp w).2
    apply (bounded g r y l ⟨_,s⟩).weaken
    rintro t ⟨p,b⟩
    have u {j} (w : j ∈ F i) : S^[j+t] y ∈ P := by
      rw [iterate_add_apply]
      exact mem_iInter₂.mp b j w
    refine ⟨p,mem_iInter₂.mpr fun j w => ?_,fun x m => mem_iInter₂.mpr fun j w => ?_⟩
    · change T^[j] (T^[t] _) ∈ U
      rw [←iterate_add_apply]
      exact (e _ (by omega) (u w)).2
    · change T^[j] (T^[t] x) ∈ U
      rw [←iterate_add_apply]
      exact mem_iInter₂.mp m _ ((h _ _).mpr ⟨by have := ((h _ _).mp w).1;omega,u w⟩)

theorem original (c : Continuous T) (o : IsOpen U) :
    Diary T x U ∈ central ↔ nested T x U := ⟨open_necessary c o,open_sufficient⟩

end
end Chorus

#print axioms Chorus.routes
#print axioms Chorus.open_weak
#print axioms Chorus.open_sufficient
#print axioms Chorus.open_necessary
#print axioms Chorus.original
