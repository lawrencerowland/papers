import Ranges
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

theorem div_here (d : t < width n) (i : ℕ) : (i * width n + t) / width n = i := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (pos _),Nat.div_eq_of_lt d,Nat.zero_add]

theorem mod_here (d : t < width n) (i : ℕ) : (i * width n + t) % width n = t := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt d]

theorem in_cell (p : i < 5) (d : t < width n) : i * width n + t < width (n+1) := by
  rw [width]
  have f := Nat.mul_le_mul_right (width n) p
  rw [Nat.succ_mul] at f
  omega

theorem at_slot (h : 0 < i) (d : t < width n) :
    W (n+1) (i * width n + t) = side (decide (3 ≤ i)) (V n (slot n) t) := by
  rw [formula,div_here d,mod_here d,if_neg h.ne']

theorem W_sub (n i : ℕ) : plainBlock n (cut (W (n+1)) (i * width n)) := by
  by_cases h : i = 0
  · subst i
    exact copy_ok (plain_ok n) false (fun t e => by
      rw [cut,Nat.zero_mul,Nat.zero_add,initial e];rfl)
  have v : slot n < width n := lt_of_le_of_lt (Nat.unpair_left_le n) (wid n)
  exact copy_ok (altered_ok v) (decide (3 ≤ i)) (fun _ d => at_slot (by omega) d)

theorem V_sub (n a i : ℕ) : plainBlock n (cut (V (n+1) a) (i * width n)) := by
  by_cases g : a = 0
  · subst a
    by_cases e : i = 0
    · subst i
      refine copy_ok (altered_ok (pos n)) false (fun t d => ?_)
      rw [cut,Nat.zero_mul,Nat.zero_add,modif,if_pos rfl,initial d,origin d]
      rfl
    refine copy_ok (W_sub n i) true (fun t _ => ?_)
    have h := Nat.mul_pos (show 0 < i by omega) (pos n)
    rw [cut,modif,if_pos rfl,if_neg (by omega : i * width n + t ≠ 0)]
    rfl
  by_cases h : a / width n = i
  · refine copy_ok (altered_ok (Nat.mod_lt a (pos n))) false (fun t d => ?_)
    rw [cut,modif,if_neg g,div_here d,if_pos h,mod_here d]
    rfl
  refine copy_ok (W_sub n i) false (fun t d => ?_)
  rw [cut,modif,if_neg g,div_here d,if_neg h]
  rfl

theorem subblock {y : Row} (p : plainBlock (n+1) y) (e : i < 5) :
    plainBlock n (cut y (i * width n)) := by
  obtain ⟨b,f|⟨a,_,f⟩⟩ := p
  · exact copy_ok (W_sub n i) b (fun _ d => f _ (in_cell e d))
  exact copy_ok (V_sub n a i) b (fun _ d => f _ (in_cell e d))

theorem split_t (n t : ℕ) : t / 5 * width (n+1) + t % 5 * width n = t * width n := by
  rw [width,← Nat.mul_assoc,← Nat.add_mul,Nat.mul_comm (t/5),Nat.div_add_mod]

theorem aligned (n t : ℕ) : plainBlock n (cut diary (t * width n)) := by
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    by_cases h : t = 0
    · subst t
      refine copy_ok (plain_ok n) false (fun i v => ?_)
      rw [cut,Nat.zero_mul,Nat.zero_add,diary_agrees v]
      rfl
    have b := subblock (ih (t/5) (by omega) (n+1)) (Nat.mod_lt t (by decide : 0 < 5))
    rwa [slice,split_t] at b

end DayZero

#print axioms DayZero.div_here
#print axioms DayZero.mod_here
#print axioms DayZero.in_cell
#print axioms DayZero.at_slot
#print axioms DayZero.W_sub
#print axioms DayZero.V_sub
#print axioms DayZero.subblock
#print axioms DayZero.split_t
#print axioms DayZero.aligned
