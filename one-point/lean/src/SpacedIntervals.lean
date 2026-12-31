import RightIdeals

/-! The example is a simplification for the special case of a single
nonzero residue, -1. Compare Glasscock and Le, Proposition 4.2. -/
namespace Inside.RightSide
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup

def modulus (k : ℕ) := (Nat.unpair k).1+2
def slot (k t : ℕ) := k*k ≤ t ∧ t < k*k+k
def chosen : Days := {t | ∃ k : ℕ, slot k t.val ∧ modulus k ∣ t.val+1}

variable {t k d l : ℕ}

theorem at_least (k : ℕ) : 2 ≤ modulus k := by unfold modulus;omega

theorem order (u : k < l) : k*k+k+k < l*l := by
  have g := Nat.mul_le_mul u u
  rw [Nat.succ_mul,Nat.mul_succ] at g
  omega

theorem same_slot (a : slot k t) (b : slot l (d+t)) (s : d*d ≤ t) : k=l := by
  unfold slot at a b
  have q : d ≤ k := by
    by_contra v
    have g := order (show k < d by omega)
    omega
  rcases lt_trichotomy k l with u|u|u
  · have := order u
    omega
  · exact u
  have := order u
  omega

theorem exclusion (d t : ℕ+) (u : t ∈ chosen) (a : d.val*d.val ≤ t.val)
    (v : d.val ∣ t.val) : d+t ∉ chosen := by
  obtain ⟨k,s,h⟩ := u
  rintro ⟨l,b,w⟩
  have r := same_slot s b a
  subst l
  change modulus k ∣ d.val+t.val+1 at w
  rw [add_assoc] at w
  have g : modulus k ∣ d.val := (Nat.dvd_add_iff_left h).mpr w
  have j : modulus k ∣ 1 := (Nat.dvd_add_iff_right (g.trans v)).mpr h
  have z := Nat.le_of_dvd Nat.zero_lt_one j
  have := at_least k
  omega

theorem avoided (p : Beta) (e : p+p=p) : chosen ∉ p := by
  intro h
  have q : chosen ∈ p+p := by rwa [e]
  obtain ⟨d,a⟩ := Filter.nonempty_of_mem (convention.mp q)
  obtain ⟨t,u,b,v,w⟩ := Filter.nonempty_of_mem (inter_mem h (inter_mem a
    (inter_mem (divisibility e d.pos) (divisibility e (Nat.mul_pos d.pos d.pos)))))
  exact exclusion d t u (Nat.le_of_dvd t.pos w) v b

theorem accepted (p : Beta) (e : p+p=p) : chosenᶜ ∈ p :=
  Ultrafilter.compl_mem_iff_not_mem.mpr (avoided p e)

theorem all_minimal_right : hyper chosenᶜ := all_right accepted

theorem for_day {m : ℕ} (g : 0 < m) (N : ℕ) :
    ∃ k ≥ N, modulus k=m+1 := by
  refine ⟨Nat.pair (m-1) N,Nat.right_le_pair _ _,?_⟩
  simp only [modulus,Nat.unpair_pair]
  omega

end
end Inside.RightSide

#print axioms Inside.RightSide.at_least
#print axioms Inside.RightSide.order
#print axioms Inside.RightSide.same_slot
#print axioms Inside.RightSide.exclusion
#print axioms Inside.RightSide.avoided
#print axioms Inside.RightSide.accepted
#print axioms Inside.RightSide.all_minimal_right
#print axioms Inside.RightSide.for_day
