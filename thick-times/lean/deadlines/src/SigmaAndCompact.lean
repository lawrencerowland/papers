import OneCompact

/- A single coordinatewise choice covers the entire target
   for every member. This is continuous on the whole cube. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
namespace Regular
variable {C : Set Word} {F : ℕ → Set Word}
open scoped Classical

theorem normalized_desc (p : normalized A C) : CompactDescription A := by
  obtain ⟨c,r,g⟩ := p
  have n : DynamicallySyndetic univ :=
    ⟨Point,inferInstance,inferInstance,inferInstance,step,step_cont,every_orbit,
      ⟨limitWord,limit_ok⟩,one,one_open,one_exists,subset_univ _⟩
  obtain ⟨_,⟨x,a,rfl⟩,_⟩ := r _ n
  refine ⟨C,lastChoice A,c,choice_cont A,r,fun y h => ?_,?_⟩
  · rw [choice_eq]
    exact (g y h).2
  ext i
  rw [mem_iUnion₂]
  constructor
  · intro t
    exact ⟨x,a,(g x a).1 t,by rw [choice_eq];exact Or.inl t⟩
  rintro ⟨y,_,u,t⟩
  rw [choice_eq] at t
  exact t.resolve_right (fun e => e u)

theorem to_sigma (p : CompactDescription A) : sigmaAllowed A := by
  obtain ⟨C,f,c,_,r,g,e⟩ := p
  refine ⟨fun _ => C,fun _ => c,by rw [iUnion_const];exact r,?_⟩
  rw [iUnion_const]
  rintro _ ⟨X,a,rfl⟩
  refine ⟨_,g X a,fun i h => ?_⟩
  rw [e]
  exact mem_iUnion₂.mpr ⟨X,a,h⟩

theorem sigma_iff : sigmaAllowed A ↔ CompactDescription A :=
  ⟨fun a => (join_good a).elim (fun _ d => normalized_desc d),to_sigma⟩

end Regular
end ThickTimes

#print axioms ThickTimes.Regular.normalized_desc
#print axioms ThickTimes.Regular.to_sigma
#print axioms ThickTimes.Regular.sigma_iff
