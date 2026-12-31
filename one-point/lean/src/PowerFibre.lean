import SinglePoint
/-! Orbit closures along multiples. A return of one point in a power component preserves the whole component. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {T : X → X} {x y z : X}
variable {K V U : Set X} {n m k t : ℕ}
variable {d e : ℕ}

def powerFibre (T : X → X) (x : X) (d : ℕ) : Set X :=
  closure {z | ∃ n, d ∣ n ∧ T^[n] x = z}

theorem power_start (T : X → X) (x : X) (d : ℕ) : x ∈ powerFibre T x d :=
  subset_closure ⟨0,dvd_zero d,rfl⟩

theorem power_closed (T : X → X) (x : X) (d : ℕ) : IsClosed (powerFibre T x d) :=
  isClosed_closure

theorem power_down (T : X → X) (x : X) (h : d ∣ e) :
    powerFibre T x e ⊆ powerFibre T x d := by
  refine closure_mono ?_
  rintro _ ⟨t,k,rfl⟩
  exact ⟨t,dvd_trans h k,rfl⟩

theorem power_shift (c : Continuous T) (h : d ∣ t) :
    MapsTo T^[t] (powerFibre T x d) (powerFibre T x d) := by
  refine MapsTo.closure ?_ (c.iterate _)
  rintro _ ⟨i,l,rfl⟩
  exact ⟨t+i,Nat.dvd_add h l,iterate_add_apply _ _ _ _⟩

theorem power_incl (c : Continuous T) (h : y ∈ powerFibre T x d) :
    powerFibre T y d ⊆ powerFibre T x d := by
  refine closure_minimal ?_ (power_closed _ _ _)
  rintro _ ⟨i,l,rfl⟩
  exact power_shift c l h

theorem carries_self [CompactSpace X] [T1Space X] (c : Continuous T) (a : Minimal T)
    (x : X) : Chorus.carries T x {x} := by
  refine ⟨isClosed_singleton,singleton_nonempty _,fun V o b => ?_⟩
  apply (bounded a c x o ⟨x,b (mem_singleton _)⟩).weaken
  rintro i ⟨l,r⟩
  exact ⟨l,r,by rintro y (rfl : y = x); exact r⟩

theorem power_back [CompactSpace X] [T2Space X] (c : Continuous T) (a : Minimal T)
    (p : 0 < d) (h : y ∈ powerFibre T x d) : x ∈ powerFibre T y d := by
  refine mem_closure_iff.mpr (fun V o u => ?_)
  obtain ⟨F,g,f,j⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds u)
  obtain ⟨W,l,w,b⟩ := mem_nhds_iff.mp g
  obtain ⟨m,r⟩ := Chorus.multiples c (carries_self c a x) w (singleton_subset_iff.mpr b) p
  let I := (Finset.range (m+1)).filter (fun t => d ∣ t)
  have sub : powerFibre T x d ⊆ ⋃ i ∈ I, T^[i] ⁻¹' F := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun i _ => f.preimage (c.iterate i))
    rintro _ ⟨i,v,rfl⟩
    obtain ⟨n,e,k,s,_,q,_⟩ := r i
    refine mem_iUnion₂.mpr ⟨n-i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),Nat.dvd_sub e s v⟩,?_⟩
    change T^[n-i] (T^[i] x) ∈ F
    rw [← iterate_add_apply,Nat.sub_add_cancel e]
    exact l q
  obtain ⟨i,s,b⟩ := mem_iUnion₂.mp (sub h)
  exact ⟨_,j b,i,(Finset.mem_filter.mp s).2,rfl⟩

theorem power_lock [CompactSpace X] [T2Space X] (c : Continuous T) (a : Minimal T)
    (p : 0 < d) (h : y ∈ powerFibre T x d) (g : T^[t] y ∈ powerFibre T x d) :
    MapsTo T^[t] (powerFibre T x d) (powerFibre T x d) := by
  have sub : powerFibre T y d ⊆ T^[t] ⁻¹' powerFibre T x d := by
    refine closure_minimal ?_ ((power_closed _ _ _).preimage (c.iterate _))
    rintro _ ⟨i,l,rfl⟩
    change T^[t] (T^[i] y) ∈ powerFibre T x d
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]
    exact power_shift c l g
  exact fun _ v => sub (power_incl c (power_back c a p h) v)

end
end Lens

#print axioms Lens.power_start
#print axioms Lens.power_closed
#print axioms Lens.power_down
#print axioms Lens.power_shift
#print axioms Lens.power_incl
#print axioms Lens.carries_self
#print axioms Lens.power_back
#print axioms Lens.power_lock
