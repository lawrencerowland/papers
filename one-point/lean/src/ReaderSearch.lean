import TablePlans
/-! Explore the transformations of all nonzero digit strings, starting after the zero projection. Only positive input integers enter the table. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}
variable {D : Reader Q}

def partialColumn (D : Reader Q) (n : ℕ) : Q → Q :=
  fun x => pass D (zeroDigit D x) n

def explored (D : Reader Q) (n : ℕ) :=
  {g | ∃ t : ℕ, 0 < t ∧ t < D.base^n ∧ partialColumn D t = g}

def nextSearch (D : Reader Q) (S : Set (Q → Q)) :=
  {g | (∃ i : ℕ, 0 < i ∧ i < D.base ∧ D.scan 1 i ∘ zeroDigit D = g) ∨
       ∃ i < D.base, ∃ f ∈ S, D.scan 1 i ∘ f = g}

theorem partial_start (D : Reader Q) : partialColumn D 0 = zeroDigit D := by
  funext j
  simp only [partialColumn,pass,D.nil,id_eq]

theorem partial_step (l : settled D) (t : ℕ) (v : i < D.base) :
    partialColumn D (D.base*t+i) = D.scan 1 i ∘ partialColumn D t := by
  funext u
  simpa only [pow_one] using aligned_read (settled_start l u)
    (show i < D.base^1 by rwa [pow_one]) t

theorem short_succ (D : Reader Q) (a : t < D.base^n) (v : i < D.base) :
    D.base*t+i < D.base^(n+1) := by
  have z := Nat.mul_le_mul_left D.base a
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at z
  rw [pow_succ']
  omega

theorem before_search (D : Reader Q) : explored D 0 = ∅ := by
  ext g
  simp only [explored,mem_setOf_eq,pow_zero,not_mem_empty,iff_false]
  rintro ⟨i,a,b,_⟩;omega

theorem search_step (l : settled D) (n : ℕ) :
    explored D (n+1) = nextSearch D (explored D n) := by
  ext g
  constructor
  · rintro ⟨t,u,v,rfl⟩
    have j := Nat.mod_lt t (positive_base D)
    have w : t / D.base < D.base^n := (Nat.div_lt_iff_lt_mul (positive_base D)).mpr
      (by rwa [pow_succ] at v)
    have e := Nat.div_add_mod t D.base
    have b := partial_step l (t/D.base) j
    rw [e] at b
    by_cases z : t/D.base = 0
    · rw [z,partial_start] at b
      rw [z,Nat.mul_zero,Nat.zero_add] at e
      exact Or.inl ⟨_,by rwa [e],j,b.symm⟩
    exact Or.inr ⟨_,j,_,⟨_,Nat.pos_of_ne_zero z,w,rfl⟩,b.symm⟩
  rintro (⟨i,u,v,rfl⟩|⟨i,v,_,⟨t,u,w,rfl⟩,rfl⟩)
  · have b := partial_step l 0 v
    rw [Nat.mul_zero,Nat.zero_add,partial_start] at b
    exact ⟨i,u,v.trans_le (Nat.le_self_pow (Nat.succ_pos n).ne' _),b⟩
  exact ⟨_,(Nat.mul_pos (positive_base D) u).trans_le (Nat.le_add_right _ _),
    short_succ D w v,partial_step l t v⟩
end
end Lens

#print axioms Lens.partial_start
#print axioms Lens.partial_step
#print axioms Lens.short_succ
#print axioms Lens.before_search
#print axioms Lens.search_step
