import Statement

/- Weaken the proposed condition as far as possible. Members
   need only have a thick set on which they are contained in
   the target. Neither equality nor continuity is required. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
namespace Regular
variable {C : Set Word} {F : ℕ → Set Word}
open scoped Classical

def sigmaAllowed (A : Set ℕ) :=
  ∃ F : ℕ → Set Word, (∀ n, IsCompact (F n)) ∧
    Robust (support '' (⋃ n, F n)) ∧ permitted A (support '' (⋃ n, F n))

def acceptable (A : Set ℕ) (x : Word) :=
  A ⊆ support x ∧ Thick (A ∪ (support x)ᶜ)

def normalized (A : Set ℕ) (C : Set Word) :=
  IsCompact C ∧ Robust (support '' C) ∧ (∀ x ∈ C, acceptable A x)

noncomputable def base (A : Set ℕ) : Word := fun i => decide (i ∈ A)

noncomputable def trim (A : Set ℕ) (n : ℕ) (x : Word) : Word :=
  fun i => if i ∈ A then true else if i < n then false else x i

noncomputable def lastChoice (A : Set ℕ) (x : Word) : Word :=
  fun i => if i ∈ A then true else !(x i)

theorem base_eq (A : Set ℕ) : support (base A) = A := by
  ext i
  simp [support,base]

theorem trim_cont (A : Set ℕ) (n : ℕ) : Continuous (trim A n) := by
  apply continuous_pi
  intro i
  unfold trim
  by_cases u : i ∈ A
  · simp [u];exact continuous_const
  by_cases e : i < n
  · simp [u,e];exact continuous_const
  simpa [u,e] using continuous_apply (π:=fun _ : ℕ => Bool) i

theorem choice_cont (A : Set ℕ) : Continuous (lastChoice A) := by
  apply continuous_pi
  intro i
  unfold lastChoice
  by_cases u : i ∈ A
  · simp [u];exact continuous_const
  simp only [if_neg u]
  exact (continuous_of_discreteTopology (f:=fun b : Bool => !b)).comp (continuous_apply i)

theorem choice_eq (A : Set ℕ) (x : Word) :
    support (lastChoice A x) = A ∪ (support x)ᶜ := by
  ext i
  by_cases u : i ∈ A <;> simp [support,lastChoice,u]

theorem trimmed (A : Set ℕ) (n : ℕ) (x : Word) :
    support (trim A n x) = A ∪ {i | n ≤ i ∧ i ∈ support x} := by
  ext i
  by_cases b : i ∈ A <;> by_cases v : i < n <;>
    simp [support,trim,b,v,Nat.not_le_of_lt,show n ≤ i ↔ ¬i<n from not_lt.symm]

theorem base_good (A : Set ℕ) : acceptable A (base A) := by
  unfold acceptable
  rw [base_eq,union_compl_self]
  exact ⟨Subset.refl _,fun k => ⟨0,fun _ _ => mem_univ _⟩⟩

theorem better (x : Word) (n : ℕ) (a : Thick H)
    (p : support x ∩ H ⊆ A) : acceptable A (trim A n x) := by
  unfold acceptable
  rw [trimmed]
  refine ⟨subset_union_left _ _,fun k => ?_⟩
  obtain ⟨t,e⟩ := a k
  refine ⟨t,fun j h => ?_⟩
  by_cases g : t+j ∈ A
  · exact Or.inl g
  exact Or.inr fun v => g (v.elim id fun w => p ⟨w.2,e j h⟩)

theorem kept (n : ℕ) (a : Syndetic (S ∩ support X)) :
    Syndetic (S ∩ support (trim A n X)) := by
  rw [trimmed]
  obtain ⟨k,p⟩ := a
  refine ⟨n+k,fun t => ?_⟩
  obtain ⟨u,c,v,l,h⟩ := p (t+n)
  exact ⟨u,by omega,by omega,l,Or.inr ⟨by omega,h⟩⟩

end Regular
end ThickTimes

#print axioms ThickTimes.Regular.base_eq
#print axioms ThickTimes.Regular.trim_cont
#print axioms ThickTimes.Regular.choice_cont
#print axioms ThickTimes.Regular.choice_eq
#print axioms ThickTimes.Regular.trimmed
#print axioms ThickTimes.Regular.base_good
#print axioms ThickTimes.Regular.better
#print axioms ThickTimes.Regular.kept
