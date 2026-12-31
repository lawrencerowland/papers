import DeleteOne
/-! Any one position in a minimal compact system can be reached at arbitrarily late times from a starting position in an arbitrarily small open patch. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

theorem reaches_from (c : Continuous T) (m : Minimal T) (y : X)
    (o : IsOpen U) (v : U.Nonempty) (N : ℕ) :
    ∃ x ∈ U, ∃ t : ℕ, N < t ∧ T^[t] x = y := by
  obtain ⟨F,w⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ℕ => T^[i] ⁻¹' U) (fun i => o.preimage (c.iterate _))
    (by
      intro x _
      obtain ⟨i,_,b⟩ := m x U o v
      exact mem_iUnion.mpr ⟨i,b⟩)
  let L := N+1+F.sup id
  obtain ⟨z,_,e⟩ := power_onto c m (show 0 < L by dsimp [L];omega) (power_start T y L)
  obtain ⟨i,b,h⟩ := mem_iUnion₂.mp (w (mem_univ z))
  have j : i ≤ F.sup id := Finset.le_sup (f:=id) b
  refine ⟨_,h,L-i,by dsimp [L];omega,?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel (by dsimp [L];omega : i ≤ L)]
  exact e

theorem exact_day (c : Continuous T) (m : Minimal T) (n : ℕ) (h : 0 < n)
    (v : ∀ x, n ∈ Diary T x U ↔ n ∈ Diary T x V) : U = V := by
  ext y
  obtain ⟨z,_,rfl⟩ := power_onto c m h (power_start T y n)
  exact ⟨fun b => ((v z).mp ⟨h,b⟩).2,fun b => ((v z).mpr ⟨h,b⟩).2⟩

theorem sporadic_dense (c : Continuous T) (m : Minimal T) (h : U ≠ V) (n : ℕ) :
    Dense {x | ∃ t > n, ¬(t ∈ Diary T x U ↔ t ∈ Diary T x V)} := by
  have a : ∃ y, ¬(y ∈ U ↔ y ∈ V) := by
    by_contra! e
    exact h (Set.ext e)
  obtain ⟨y,d⟩ := a
  intro x
  apply mem_closure_iff.mpr
  intro O o b
  obtain ⟨z,v,t,r,rfl⟩ := reaches_from c m y o ⟨x,b⟩ n
  have g : 0 < t := by omega
  exact ⟨z,v,t,r,fun w => d ⟨fun l => (w.mp ⟨g,l⟩).2,fun l => (w.mpr ⟨g,l⟩).2⟩⟩
end
end Lens

#print axioms Lens.reaches_from
#print axioms Lens.exact_day
#print axioms Lens.sporadic_dense
