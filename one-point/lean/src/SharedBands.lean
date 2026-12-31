import InfiniteBands
/-! One subsequence of any unbounded chain of divisors works simultaneously for a countable family of dynamical central syndetic sets. The gaps may obey an extra lower bound. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {d r : ℕ → ℕ} {i j n k t : ℕ} {S A I J : Dates}

theorem shared_bands (h : chainLaw d) (A : ℕ → Dates) (c : ∀ i, A i ∈ central)
    (L : ℕ → ℕ → ℕ) :
    ∃ r : ℕ → ℕ, r 0 = 0 ∧ StrictMono r ∧ (∀ n, L n (r n) < r (n+1)) ∧
      ∀ i I, A i ∩ allot (d ∘ r) I ∈ central ↔ I.Infinite := by
  choose S a z g using fun i => central_seed (c i)
  have m (k n i : ℕ) : ∃ t, 1 ≤ t ∧ d k ∣ t ∧ matchAt (S i) (n+1) t :=
    (positive_power (a i) (d k) (chain_pos h k) (n+1)).late 1
  choose t b q v using m
  let F (n k : ℕ) := (Finset.range (n+1)).sup (t k n)
  obtain ⟨r,e,p,l⟩ := long_steps fun n k => L n k + F n k
  refine ⟨r,e,p,fun n => (Nat.le_add_right _ _).trans_lt (l n),fun i I =>
    band_criterion (k:=i) (subchain h p) (a i) (z i) (g i) ?_ I⟩
  intro n w
  refine ⟨t (r n) n i,⟨q _ _ _,Nat.not_dvd_of_pos_of_lt (b _ _ _) ?_⟩,v _ _ _⟩
  have j : t (r n) n i ≤ F n (r n) :=
    Finset.le_sup (f:=t (r n) n) (Finset.mem_range.mpr (Nat.lt_succ_of_le w))
  exact j.trans_lt (((Nat.le_add_left _ _).trans_lt (l n)).trans (h.1 _))

theorem allot_disjoint (h : chainLaw d) (g : Disjoint I J) :
    Disjoint (allot d I) (allot d J) := by
  apply Set.disjoint_left.mpr
  rintro t ⟨i,b,v⟩ ⟨j,c,q⟩
  obtain rfl := le_antisymm (band_past h q v.1) (band_past h v q.1)
  exact Set.disjoint_left.mp g b c

theorem allot_total (h : chainLaw d) (b : 0 < t) (g : d 0 ∣ t) : t ∈ allot d univ := by
  by_contra e
  have w (n : ℕ) : d n ∣ t := by
    induction n with
    | zero => exact g
    | succ n ih =>
      by_contra u
      exact e ⟨n,mem_univ _,ih,u⟩
  exact Nat.not_dvd_of_pos_of_lt b (h.1 t) (w t)

def share (i : ℕ) := {n : ℕ | n.unpair.1 = i}

theorem share_infinite (i : ℕ) : (share i).Infinite := by
  intro f
  obtain ⟨n,b⟩ := f.bddAbove
  have z : Nat.pair i (n+1) ∈ share i := by simp [share]
  exact Nat.not_succ_le_self n ((Nat.right_le_pair i (n+1)).trans (b z))

theorem share_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (share i) (share j) :=
  Set.disjoint_left.mpr fun _ a b => h (Eq.trans (Eq.symm a) b)

end
end Lens

#print axioms Lens.shared_bands
#print axioms Lens.allot_disjoint
#print axioms Lens.allot_total
#print axioms Lens.share_infinite
#print axioms Lens.share_disjoint
