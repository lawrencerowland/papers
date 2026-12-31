import DateBands
/-! One copy inside a band can be repeated there with bounded gaps. This suffices to retain positive recurrence on every infinite union of prepared bands. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {d r : ℕ → ℕ} {i j n k t : ℕ} {S A I J : Dates}

theorem repeat_band (a : positive S) (h : chainLaw d)
    (q : inBand d n t) (v : matchAt S (n+1) t) :
    Often (fun u => inBand d n u ∧ matchAt S (n+1) u) := by
  obtain ⟨m,g⟩ := positive_power a (d (n+1)) (chain_pos h _) (t+(n+1))
  refine ⟨m+t,fun b => ?_⟩
  obtain ⟨u,l,r,c,w⟩ := g b
  refine ⟨u+t,by omega,by omega,
    ⟨Nat.dvd_add (dvd_trans (h.2 (Nat.le_succ n)) c) q.1,
      fun e => q.2 ((Nat.dvd_add_right c).mp e)⟩,fun i p f => ?_⟩
  rw [Nat.add_assoc]
  exact w _ (by omega) (v _ p f)

theorem keep_bands (h : chainLaw d) (a : positive S) (z : 0 ∈ S)
    (v : ∀ n ≥ k, ∃ t, inBand d n t ∧ matchAt S (n+1) t) (w : I.Infinite) :
    positive (insert 0 (S ∩ allot d I)) := by
  intro l
  obtain ⟨n,e,m⟩ := w.exists_gt (l+k)
  obtain ⟨t,b,j⟩ := v n (by omega)
  apply (repeat_band a h b j).weaken
  rintro u ⟨q,g⟩ i r (rfl|y)
  · rw [Nat.add_zero]
    exact Or.inr ⟨g _ (by omega) z,n,e,q⟩
  · obtain ⟨f,s⟩ := y
    have p : 0 < i := by
      obtain ⟨_,_,a⟩ := s
      exact band_pos a
    exact Or.inr ⟨g _ (by omega) f,band_shift h q.1 p (by omega) s⟩

theorem band_criterion (h : chainLaw d) (a : positive S) (z : 0 ∈ S)
    (g : ∀ t ∈ S, 0 < t → t ∈ A)
    (v : ∀ n ≥ k, ∃ t, inBand d n t ∧ matchAt S (n+1) t) (I : Dates) :
    A ∩ allot d I ∈ central ↔ I.Infinite := by
  refine ⟨finite_bands h (inter_subset_right _ _),fun w =>
    seed_central (keep_bands h a z v w) (mem_insert _ _) ?_⟩
  rintro t e p
  obtain ⟨q,r⟩ := (mem_insert_iff.mp e).resolve_left p.ne'
  exact ⟨g _ q p,r⟩

theorem subchain (h : chainLaw d) (g : StrictMono r) : chainLaw (d ∘ r) :=
  ⟨fun i => (g.id_le i).trans_lt (h.1 _),fun _ _ w => h.2 (g.monotone w)⟩

theorem long_steps (L : ℕ → ℕ → ℕ) : ∃ r : ℕ → ℕ, r 0 = 0 ∧ StrictMono r ∧
    ∀ n, L n (r n) < r (n+1) := by
  let r : ℕ → ℕ := Nat.rec 0 (fun n m => m + L n m + 1)
  have eq (n : ℕ) : r (n+1) = r n + L n (r n) + 1 := rfl
  exact ⟨r,rfl,strictMono_nat_of_lt_succ (fun n => by rw [eq];omega),
    fun n => by rw [eq];omega⟩

end
end Lens

#print axioms Lens.repeat_band
#print axioms Lens.keep_bands
#print axioms Lens.band_criterion
#print axioms Lens.subchain
#print axioms Lens.long_steps
