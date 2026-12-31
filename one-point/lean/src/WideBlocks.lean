import RowWord
/-! Every aligned block of size two to the n is an initial block after a common motion. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}

theorem block_small (u : i < 2^n) (v : t < 2^m) :
    2^n*t+i < 2^(n+m) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_left (2^n) v
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at h
  omega

theorem chunk_form (n m t : ℕ) (v : t < 2^m) :
    ∃ F, (printed F ∨ F = id) ∧
      ∀ i < 2^n, tiles (n+m) (2^n*t+i) = tiles n i ∘ F := by
  induction m generalizing t with
  | zero =>
    rw [pow_zero] at v
    have e : t = 0 := by omega
    exact ⟨id,Or.inr rfl,fun i _ => by simp [e]⟩
  | succ m ih =>
    by_cases a : t < 2^m
    · obtain ⟨F,b,r⟩ := ih _ a
      refine ⟨F,b,fun i h => ?_⟩
      rw [Nat.add_succ,tiles,if_pos (block_small h a),r i h]
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp a)
      rw [pow_succ] at v
      obtain ⟨F,b,r⟩ := ih t (by omega)
      refine ⟨F ∘ instr (n+m),Or.inl (printed_comp b (printed_order _)),fun i h => ?_⟩
      rw [Nat.add_succ,tiles,mul_add,← pow_add,add_assoc,if_neg (not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left,r _ h]
      rfl

theorem chunk_word (n t : ℕ) :
    ∃ F, (printed F ∨ F = id) ∧
      ∀ i < 2^n, ∀ y, sequenceOf y (2^n*t+i) = sequenceOf (F y) i := by
  obtain ⟨F,a,h⟩ := chunk_form n t t (Nat.lt_two_pow t)
  refine ⟨F,a,fun i u y => ?_⟩
  rw [seq_short _ (block_small u (Nat.lt_two_pow t)),h i u,seq_short _ u]
  rfl

theorem next_chunk (n s : ℕ) : ∃ a, s ≤ 2^n*a ∧ 2^n*a ≤ s+2^n := by
  refine ⟨s/2^n+1,?_⟩
  rw [mul_add,mul_one]
  have h := Nat.div_add_mod s (2^n)
  omega

theorem many_orders {Q : Type} [Finite Q] (q : Q → FullOrder) (m : ℕ) :
    ∃ n, ∀ a, ∃ F, (printed F ∨ F = id) ∧
      ∀ d : Q, ∃ t, a ≤ t ∧ t ≤ a+2^n+2^n ∧ 0 < t ∧
      ∀ i < m, ∀ y, sequenceOf y (t+i) = sequenceOf (playRow (q d) (F y)) i := by
  choose k big v using fun d => do_later (q d) m
  obtain ⟨b,r⟩ := (finite_range k).bddAbove
  refine ⟨b+1,fun a => ?_⟩
  obtain ⟨t,c,u⟩ := next_chunk (b+1) a
  obtain ⟨F,l,h⟩ := chunk_word (b+1) t
  refine ⟨F,l,fun d => ?_⟩
  have z : k d + 1 ≤ b+1 := Nat.succ_le_succ (r (mem_range_self _))
  have w : 2^(k d+1) ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide : 0 < 2) z
  rw [pow_succ 2 (k d)] at w
  have e := (big d).trans_lt (Nat.lt_two_pow (k d))
  refine ⟨2^(b+1)*t+2^(k d),by omega,by omega,by omega,fun i j y => ?_⟩
  rw [add_assoc,h _ (by omega),seq_after _ (j.trans e),v d]
end
end Lens

#print axioms Lens.block_small
#print axioms Lens.chunk_form
#print axioms Lens.chunk_word
#print axioms Lens.next_chunk
#print axioms Lens.many_orders
