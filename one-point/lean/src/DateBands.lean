import PowerFibre
/-! An infinite selection of suitable divisibility bands preserves a dynamical central syndetic set. A finite selection never does. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {d r : ℕ → ℕ} {i j n k t : ℕ} {S A I J : Dates}

def chainLaw (d : ℕ → ℕ) : Prop :=
  (∀ i, i < d i) ∧ ∀ ⦃i j⦄, i ≤ j → d i ∣ d j

def inBand (d : ℕ → ℕ) (i t : ℕ) := d i ∣ t ∧ ¬d (i+1) ∣ t

def allot (d : ℕ → ℕ) (I : Dates) : Dates := {t | ∃ i ∈ I, inBand d i t}

theorem chain_pos (h : chainLaw d) (i : ℕ) : 0 < d i := (Nat.zero_le i).trans_lt (h.1 _)

theorem band_pos (a : inBand d i t) : 0 < t :=
  Nat.pos_of_ne_zero fun e => a.2 (by rw [e];exact dvd_zero _)

theorem band_past (h : chainLaw d) (a : inBand d i t) (b : d j ∣ t) : j ≤ i :=
  le_of_not_gt fun e => a.2 (dvd_trans (h.2 e) b)

theorem band_shift (h : chainLaw d) (w : d n ∣ t) (b : 0 < i) (e : i ≤ n)
    (q : i ∈ allot d I) : t+i ∈ allot d I := by
  obtain ⟨j,u,v⟩ := q
  have l := Nat.le_of_dvd b v.1
  have r := h.1 j
  have a : d (j+1) ∣ t := dvd_trans (h.2 (by omega : j+1 ≤ n)) w
  exact ⟨j,u,Nat.dvd_add (dvd_trans (h.2 (Nat.le_succ j)) a) v.1,
    fun f => v.2 ((Nat.dvd_add_right a).mp f)⟩

theorem central_seed (c : A ∈ central) :
    ∃ S : Dates, positive S ∧ 0 ∈ S ∧ ∀ t ∈ S, 0 < t → t ∈ A := by
  obtain ⟨X,b,e,l,T,f,u,x,V,o,v,w⟩ := c
  refine ⟨_,Chorus.copies f (carries_self f u x) o (singleton_subset_iff.mpr v),
    mem_insert _ _,fun t s p => ?_⟩
  exact w t p ((mem_insert_iff.mp s).resolve_left p.ne').2.1

theorem seed_central (a : positive S) (b : 0 ∈ S) (w : ∀ t ∈ S, 0 < t → t ∈ A) :
    A ∈ central := by
  obtain ⟨r,h,e,z⟩ := (positive_power a).keep 0
  obtain ⟨X,p,d,m,T,u,l,x,U,o,v,g⟩ := Orbit.positive h ((z _ le_rfl).mpr b)
  exact ⟨X,p,d,m,T,u,l,x,U,o,v,fun i j s => w i (e i (g i j s).2) j⟩

theorem central_multiple (c : A ∈ central) (q : 0 < n) : ∃ t ∈ A, n ∣ t := by
  obtain ⟨X,b,e,_l,T,f,u,x,V,o,v,w⟩ := c
  obtain ⟨t,_,p,d,j⟩ := (in_power u f o v n q).late 0
  exact ⟨t,w t p j,d⟩

theorem finite_bands (h : chainLaw d) (b : A ⊆ allot d I) (v : A ∈ central) : I.Infinite := by
  intro l
  obtain ⟨m,g⟩ := l.bddAbove
  obtain ⟨t,e,j⟩ := central_multiple v (chain_pos h (m+1))
  obtain ⟨i,p,q⟩ := b e
  have a := band_past h q j
  exact (Nat.not_succ_le_self m) (a.trans (g p))

end
end Lens

#print axioms Lens.chain_pos
#print axioms Lens.band_pos
#print axioms Lens.band_past
#print axioms Lens.band_shift
#print axioms Lens.central_seed
#print axioms Lens.seed_central
#print axioms Lens.central_multiple
#print axioms Lens.finite_bands
