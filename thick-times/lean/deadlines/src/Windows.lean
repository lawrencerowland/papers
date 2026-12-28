import Deadlines

/- Conversely there is no need to choose stretches coherently.
   Keep A. Outside A, add each late position from which
   the next h places contain no hit in S ∩ A. This repairs
   bounded waiting on S and leaves good stretches intact. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
namespace Regular
variable {C : Set Word} {F : ℕ → Set Word}
open scoped Classical

def candidates (A : Set ℕ) (d : ℕ → ℕ) :=
  {x : Word | A ⊆ support x} ∩ ⋂ n, misses A d n

theorem upper_closed (A : Set ℕ) : IsClosed {x : Word | A ⊆ support x} := by
  apply isClosed_iff_nhds.mpr
  intro x e i v
  obtain ⟨y,u,w⟩ := e (PiNat.cylinder x (i+1))
    ((PiNat.isOpen_cylinder (fun _ => Bool) x (i+1)).mem_nhds (PiNat.self_mem_cylinder _ _))
  change x i = true
  rw [←u i (by omega)]
  exact w v

theorem misses_closed (A : Set ℕ) (d : ℕ → ℕ) (n : ℕ) :
    IsClosed (misses A d n) := by
  have y : misses A d n = ⋃ t ∈ Icc n (d n), avoids A n t := by
    ext x
    rw [mem_iUnion₂]
    exact ⟨fun ⟨t,f,g,r⟩ => ⟨t,⟨f,g⟩,r⟩,fun ⟨t,⟨f,g⟩,r⟩ => ⟨t,f,g,r⟩⟩
  rw [y]
  exact (finite_Icc _ _).isClosed_biUnion (fun t _ => avoids_closed A n t)

theorem available (A : Set ℕ) (d : ℕ → ℕ) : IsCompact (candidates A d) :=
  ((upper_closed A).inter (isClosed_iInter (misses_closed A d))).isCompact

theorem good (d : ℕ → ℕ) (e : X ∈ candidates A d) : acceptable A X := by
  refine ⟨e.1,fun n => ?_⟩
  obtain ⟨t,_,_,g⟩ := mem_iInter.mp e.2 n
  refine ⟨t,fun j u => ?_⟩
  by_cases h : t+j ∈ support X
  · exact Or.inl (g j u h)
  exact Or.inr h

def repair (A S : Set ℕ) (h k : ℕ) :=
  A ∪ {j | 2*k ≤ j ∧ ¬∃ u, j ≤ u ∧ u < j+h ∧ u ∈ A ∩ S}

theorem restored (A : Set ℕ) (h k : ℕ) (g : Syndetic S) :
    Syndetic (S ∩ repair A S h k) := by
  obtain ⟨b,e⟩ := g
  refine ⟨2*k+b+h,fun n => ?_⟩
  obtain ⟨t,u,v,l⟩ := e (n+2*k)
  by_cases f : ∃ w, t ≤ w ∧ w < t+h ∧ w ∈ A ∩ S
  · obtain ⟨w,i,j,p,q⟩ := f
    exact ⟨w,by omega,by omega,q,Or.inl p⟩
  exact ⟨t,by omega,by omega,l,Or.inr ⟨by omega,f⟩⟩

theorem in_good (e : stretch (A ∩ S) h n t) (k : ℕ) :
    base (repair A S h k) ∈ avoids A n t := by
  intro j l b
  rw [base_eq] at b
  exact b.resolve_right (fun p => p.2 (e j l))

theorem timed_normalized (a : timed A) : ∃ C, normalized A C := by
  obtain ⟨d,v⟩ := a
  let w := fun n => max n (d n)
  refine ⟨candidates A w,available _ _,?_,fun _ e => good _ e⟩
  intro S e
  obtain ⟨h,k,q⟩ := v S e
  have p : base (repair A S h k) ∈ candidates A w := by
    refine ⟨?_,mem_iInter.mpr (fun n => ?_)⟩
    · change A ⊆ support _
      rw [base_eq]
      exact subset_union_left _ _
    by_cases u : n ≥ k
    · obtain ⟨t,y,z,f⟩ := q n u
      exact ⟨t,y,z.trans (le_max_right ..),in_good f k⟩
    refine ⟨n,le_rfl,le_max_left ..,fun j l b => ?_⟩
    rw [base_eq] at b
    exact b.resolve_right (fun z => by have := z.1;omega)
  refine ⟨_,mem_image_of_mem _ p,?_⟩
  obtain ⟨E,top,c,_metr,T,y,z,x,U,u,l,g⟩ := e
  rw [base_eq]
  exact restored _ _ _ (up (gaps z y x u l) g)

theorem criterion : CompactDescription A ↔ timed A :=
  ⟨timing,fun a => (timed_normalized a).elim fun _ h => normalized_desc h⟩

end Regular
end ThickTimes

#print axioms ThickTimes.Regular.upper_closed
#print axioms ThickTimes.Regular.misses_closed
#print axioms ThickTimes.Regular.available
#print axioms ThickTimes.Regular.good
#print axioms ThickTimes.Regular.restored
#print axioms ThickTimes.Regular.in_good
#print axioms ThickTimes.Regular.timed_normalized
#print axioms ThickTimes.Regular.criterion
