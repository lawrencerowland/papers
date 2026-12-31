import HalfGrid
/-! Equal lengths tending to infinity, at most d blocks at each length. No compatibility of the grids is required. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {w : Word} {m n i j k d t : ℕ} {x y : Orbit.Phase w}
variable {F : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}
variable {L R : Set Inside.Beta} {p : Inside.Beta}

def boundedTiles (w : Word) (d : ℕ) :=
  ∀ n, ∃ m > n, ∃ v : Fin d → Word, ∀ t, ∃ j, ∀ i < m, w (m*t+i) = v j i

def phasePowers (x : Orbit.Phase w) :=
  {y | ∀ m : ℕ, 0 < m → y ∈ powerFibre Orbit.step x m}

def survives (K : Set (Orbit.Phase w)) := ∀ n : ℕ, InjOn Orbit.step^[n] K

theorem uniform_tiles {Q : Type} [Fintype Q] {D : Reader Q} {z : Q}
    (a : firstState D z) (o : Q → Bool) :
    boundedTiles (readerWord D z o) (Fintype.card Q) := by
  intro n
  refine ⟨D.base^n,Nat.lt_pow_self D.large _,
    fun j i => o (D.scan n i ((Fintype.equivFin Q).symm j)),fun k =>
      ⟨Fintype.equivFin _ (pass D z k),fun i l => ?_⟩⟩
  simp only [readerWord,comp_apply,aligned_read a l,Equiv.symm_apply_apply]

theorem powers_see (a : y ∈ phasePowers x) (b : 0 < m) (k : ℕ) :
    ∃ t : ℕ, ∀ i < k, y.val i = x.val (m*t+i) := by
  obtain ⟨_,u,_,⟨t,rfl⟩,rfl⟩ := mem_closure_iff.mp (a m b)
    (Subtype.val ⁻¹' PiNat.cylinder y.val k)
    ((PiNat.isOpen_cylinder _ _ _).preimage continuous_subtype_val)
    (PiNat.self_mem_cylinder _ _)
  exact ⟨t,fun i l => (u i l).symm.trans (Orbit.evaluate _ _ _)⟩

theorem aligned_sample (a : (↑F : Set _) ⊆ phasePowers x) (b : 0 < m) (k : ℕ) :
    ∃ r < m, ∃ t : F → ℕ, ∀ y : F, ∀ i < k, y.val.val i = w (m*t y+r+i) := by
  choose q v using fun y : F => powers_see (a y.property) b k
  obtain ⟨u,l⟩ := (finite_range fun y : F => m*q y).bddAbove
  obtain ⟨j,e⟩ := x.property (u+k)
  refine ⟨j%m,Nat.mod_lt _ b,fun y => j/m+q y,fun y i h => ?_⟩
  have p : m*q y ≤ u := l (mem_range_self _)
  have z := Nat.div_add_mod j m
  rw [v y i h,e _ (by omega),Nat.mul_add]
  congr 1
  omega

theorem distinguish_tail (a : survives (↑F : Set (Orbit.Phase w))) (n : ℕ) :
    ∃ k : ℕ, n < k ∧ ∀ y z : F, (∀ i, n ≤ i → i < k → y.val.val i = z.val.val i) → y = z := by
  have q (s : F × F) : ∃ i ≥ n,
      s.1.val.val i = s.2.val.val i → s.1 = s.2 := by
    by_contra! h
    refine (h n le_rfl).2 (Subtype.ext (a n s.1.property s.2.property ?_))
    apply Subtype.ext
    funext j
    rw [Orbit.evaluate,Orbit.evaluate]
    exact (h _ (Nat.le_add_right _ _)).1
  choose r e g using q
  obtain ⟨m,t⟩ := (finite_range r).bddAbove
  refine ⟨m+n+1,by omega,fun y z h => g (y,z) (h _ (e _) ?_)⟩
  have u : r (y,z) ≤ m := t (mem_range_self _)
  omega
end
end Lens

#print axioms Lens.uniform_tiles
#print axioms Lens.powers_see
#print axioms Lens.aligned_sample
#print axioms Lens.distinguish_tail
