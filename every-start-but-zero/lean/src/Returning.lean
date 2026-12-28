import Witness
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

/- The obstruction applies to every recurrent point. No
   compactness or minimality is needed for this implication. -/
variable {E : Type*} [TopologicalSpace E] {T : E → E} {x : E}

def comesBack (T : E → E) (x : E) :=
  ∀ U : Set E, IsOpen U → x ∈ U → ∃ t : ℕ, 0 < t ∧ T^[t] x ∈ U

def atResidue (T : E → E) (x : E) (b r : ℕ) :=
  ∀ U : Set E, IsOpen U → x ∈ U → ∃ t : ℕ, 0 < t ∧ T^[t] x ∈ U ∧ t%b = r%b

theorem one_residue (p : comesBack T x) (g : 0 < b) : ∃ r, atResidue T x b r := by
  by_contra h
  have f : ∀ r : Fin b, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ t : ℕ, 0 < t → T^[t] x ∈ U → t%b ≠ r.val%b := by
    intro r
    have e : ¬ atResidue T x b r.val := fun v => h ⟨_,v⟩
    unfold atResidue at e
    push_neg at e
    exact e
  choose U z y v using f
  have d : x ∈ ⋂ i, U i := mem_iInter.mpr y
  obtain ⟨t,l,m⟩ := p _ (isOpen_iInter_of_finite z) d
  let i : Fin b := ⟨t%b,Nat.mod_lt _ g⟩
  exact v i t l (mem_iInter.mp m i) (Nat.mod_eq_of_lt i.isLt).symm

theorem join_residues (f : Continuous T) (p : atResidue T x b r) (q : atResidue T x b s) :
    atResidue T x b (r+s) := by
  intro U o v
  obtain ⟨t,a,c,e⟩ := p U o v
  obtain ⟨u,l,d,h⟩ := q _ (o.preimage (f.iterate t)) c
  refine ⟨t+u,by omega,?_,?_⟩
  · rw [iterate_add_apply]
    exact d
  rw [Nat.add_mod,e,h,← Nat.add_mod]

theorem times_residue (f : Continuous T) (p : atResidue T x b r) (h : 0 < i) :
    atResidue T x b (i*r) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases d : i = 0
    · rw [d,Nat.one_mul]
      exact p
    rw [Nat.succ_mul]
    exact join_residues f (ih (by omega)) p

theorem power_return (f : Continuous T) (p : comesBack T x) (g : 0 < b) (U : Set E)
    (o : IsOpen U) (v : x ∈ U) : ∃ t : ℕ, 0 < t ∧ T^[t] x ∈ U ∧ b ∣ t := by
  obtain ⟨r,e⟩ := one_residue p g
  obtain ⟨t,a,d,h⟩ := times_residue f e g U o v
  rw [Nat.mul_mod_right] at h
  exact ⟨_,a,d,(Nat.dvd_iff_mod_eq_zero _ _).mpr h⟩

theorem failure (f : Continuous T) (p : comesBack T x) (U : Set E) (o : IsOpen U)
    (v : x ∈ U) : ¬ ∀ t : ℕ, 0 < t → T^[t] x ∈ U → t ∈ redDays := by
  intro q
  obtain ⟨u,r,l⟩ := p U o v
  obtain ⟨b,g,h⟩ := clash (q u r l)
  obtain ⟨t,a,⟨e,d⟩,y⟩ := power_return f p g (U ∩ T^[u] ⁻¹' U)
    (o.inter (o.preimage (f.iterate u))) ⟨v,l⟩
  apply h t y (q t a e)
  apply q _ (by omega)
  rw [Nat.add_comm,iterate_add_apply]
  exact d

theorem misses : ¬dcS redDays := by
  rintro ⟨D,top,_c,_m,F,q,r,y,U,o,v,s⟩
  have h : comesBack F y := by
    intro V p d
    obtain ⟨t,w⟩ := r y V p ⟨y,d⟩
    exact ⟨_,Nat.succ_pos t,w⟩
  exact failure q h U o v s

end DayZero

#print axioms DayZero.one_residue
#print axioms DayZero.join_residues
#print axioms DayZero.times_residue
#print axioms DayZero.power_return
#print axioms DayZero.failure
#print axioms DayZero.misses
