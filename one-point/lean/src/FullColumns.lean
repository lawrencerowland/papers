import FreeDigits
/-! When the nonzero letters form a transformation semigroup, the finite search stops after one digit. If they can restore the initial state then all prefixes recur with bounded gaps. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}
variable {D : Reader Q}
variable {S : Set (Q → Q)} {f g : Q → Q}

theorem complete_column (h : fullAlphabet D S)
    (c : ∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S) : range (compressed D) = S := by
  have a := identity_settled h.1
  have y (V) (e : V ⊆ S) : nextSearch D V = S := by
    ext g
    constructor
    · rintro (⟨i,l,b,rfl⟩|⟨i,b,f,u,rfl⟩)
      · rw [h.1,comp_id]
        exact h.2.1 _ l b
      by_cases t : i=0
      · rw [t,show D.scan 1 0 = id from h.1]
        exact e u
      exact c _ (h.2.1 _ (Nat.pos_of_ne_zero t) b) _ (e u)
    intro q
    obtain ⟨i,l,b,r⟩ := h.2.2 g q
    exact Or.inl ⟨_,l,b,by rw [r,h.1,comp_id]⟩
  have z : explored D 1 = S :=
    (search_step a 0).trans (y _ ((before_search D).subset.trans (empty_subset _)))
  have j : explored D (1+1) = explored D 1 :=
    (search_step a 1).trans ((y _ z.subset).trans z.symm)
  rw [search_table a j,z,h.1]
  exact image_id' S

theorem letter_state (l : zeroDigit D = id) (x : Q) (a : i < D.base) :
    pass D x i = D.scan 1 i x :=
  read_short (identity_first l x) (by rwa [pow_one])

theorem can_restore (h : fullAlphabet D S)
    (c : ∀ y : Q, ∃ f ∈ S, f y = x) (o : Q → Bool) : Uniform (readerWord D x o) := by
  intro n
  let m := D.base^(n+1)
  have p : 0 < m := pow_pos (positive_base D) _
  refine ⟨m+m,fun s => ?_⟩
  let k := s/m+1
  obtain ⟨f,g,e⟩ := c (pass D x k)
  obtain ⟨i,_,u,r⟩ := h.2.2 f g
  have v : pass D x (D.base*k+i) = x := by
    have h' := aligned_read (identity_first h.1 x)
      (show i < D.base^1 by rwa [pow_one]) k
    rwa [pow_one,r,e] at h'
  have z := Nat.div_add_mod s m
  have t := Nat.mod_lt s p
  have w : D.base^n*i < m := by
    dsimp only [m]
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left u (pow_pos (positive_base D) _)
  have b : D.base^n*(D.base*k+i) = m*(s/m)+m+D.base^n*i := by
    rw [mul_add,←mul_assoc,←pow_succ]
    change m*(s/m+1)+_ = _
    rw [mul_add,mul_one]
  have lo : s ≤ m*(s/m)+m+D.base^n*i :=
    z.ge.trans ((Nat.add_le_add_left t.le _).trans (Nat.le_add_right _ _))
  have hi : m*(s/m)+m+D.base^n*i ≤ s+(m+m) := by omega
  refine ⟨D.base^n*(D.base*k+i),b.symm ▸ lo,b.symm ▸ hi,fun j a => ?_⟩
  have j' := a.trans (Nat.lt_pow_self D.large n)
  simp only [readerWord,comp_apply]
  rw [aligned_read (identity_first h.1 x) j',v,read_short (identity_first h.1 x) j']
end
end Lens

#print axioms Lens.complete_column
#print axioms Lens.letter_state
#print axioms Lens.can_restore
