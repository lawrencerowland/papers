import SigmaAndCompact

/- A deadline for finding an interval. The gap h may depend
   on S but must work at all sufficiently large lengths.
   The endpoints d(n) must be fixed before S is named. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
namespace Regular
variable {C : Set Word} {F : ℕ → Set Word}
open scoped Classical

def avoids (A : Set ℕ) (n t : ℕ) :=
  {x : Word | ∀ j < n, t+j ∈ support x → t+j ∈ A}

def misses (A : Set ℕ) (d : ℕ → ℕ) (n : ℕ) :=
  {x : Word | ∃ t, n ≤ t ∧ t ≤ d n ∧ x ∈ avoids A n t}

def stretch (M : Set ℕ) (h n t : ℕ) :=
  ∀ j < n, ∃ u, t+j ≤ u ∧ u < t+j+h ∧ u ∈ M

def found (A : Set ℕ) (d : ℕ → ℕ) :=
  ∀ S, DynamicallySyndetic S → ∃ h k, ∀ n ≥ k,
    ∃ t, n ≤ t ∧ t ≤ d n ∧ stretch (A ∩ S) h n t

def timed (A : Set ℕ) := ∃ d : ℕ → ℕ, found A d

theorem avoids_open (A : Set ℕ) (n t : ℕ) : IsOpen (avoids A n t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x e
  apply Filter.mem_of_superset ((PiNat.isOpen_cylinder (fun _ => Bool) x (t+n)).mem_nhds
    (PiNat.self_mem_cylinder _ _))
  intro y u j l p
  exact e j l (by change x (t+j) = true;rw [←u (t+j) (by omega)];exact p)

theorem avoids_closed (A : Set ℕ) (n t : ℕ) : IsClosed (avoids A n t) := by
  apply isClosed_iff_nhds.mpr
  intro x e j l p
  obtain ⟨y,u,w⟩ := e (PiNat.cylinder x (t+n))
    ((PiNat.isOpen_cylinder (fun _ => Bool) x (t+n)).mem_nhds (PiNat.self_mem_cylinder _ _))
  exact w j l (by change y (t+j) = true;rw [u (t+j) (by omega)];exact p)

theorem deadline (a : normalized A C) (n : ℕ) :
    ∃ d, ∀ x ∈ C, ∃ t, n ≤ t ∧ t ≤ d ∧ x ∈ avoids A (2*n) t := by
  let f := fun i => avoids A (2*n) (n+i)
  have h : C ⊆ ⋃ i, f i := by
    intro x e
    obtain ⟨t,l,b⟩ := segment (a.2.2 x e).2 (2*n) n
    have u : x ∈ avoids A (2*n) t :=
      fun j y w => (b j y).resolve_right (fun q => q w)
    exact mem_iUnion.mpr ⟨t-n,by dsimp only [f];rwa [Nat.add_sub_of_le l]⟩
  obtain ⟨s,p⟩ := a.1.elim_finite_subcover f (fun _ => avoids_open _ _ _) h
  refine ⟨n+s.sup id,fun x l => ?_⟩
  obtain ⟨i,g,v⟩ := mem_iUnion₂.mp (p l)
  exact ⟨n+i,Nat.le_add_right _ _,Nat.add_le_add_left (Finset.le_sup (f:=id) g) n,v⟩

theorem rates (a : normalized A C) : timed A := by
  choose d w using deadline a
  refine ⟨d,fun S e => ?_⟩
  obtain ⟨_,⟨x,v,rfl⟩,h,p⟩ := a.2.1 S e
  refine ⟨h,h,fun n l => ?_⟩
  obtain ⟨t,m,o,g⟩ := w n x v
  refine ⟨t,m,o,fun j u => ?_⟩
  obtain ⟨r,q,b,y,z⟩ := p (t+j)
  refine ⟨r,q,b,?_,y⟩
  have c : r = t + (r-t) := by omega
  exact c.symm ▸ g (r-t) (by omega) (c ▸ z)

theorem timing (a : CompactDescription A) : timed A :=
  (join_good (to_sigma a)).elim (fun _ h => rates h)

end Regular
end ThickTimes

#print axioms ThickTimes.Regular.avoids_open
#print axioms ThickTimes.Regular.avoids_closed
#print axioms ThickTimes.Regular.deadline
#print axioms ThickTimes.Regular.rates
#print axioms ThickTimes.Regular.timing
