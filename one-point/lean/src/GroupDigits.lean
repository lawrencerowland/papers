import BoundedReader
/-! Grouping digits into fixed lengths can always make the zero transformation idempotent. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}
variable {D : Reader Q}

def settled (D : Reader Q) := ∀ n : ℕ, 0 < n → D.scan n 0 = D.scan 1 0

theorem group_base (D : Reader Q) (l : 0 < d) : 1 < D.base^d := by
  exact D.large.trans_le (Nat.le_self_pow l.ne' _)

def grouped (D : Reader Q) (l : 0 < d) : Reader Q where
  base := D.base^d
  large := group_base D l
  scan := fun n => D.scan (d*n)
  nil := fun t => by simp only [mul_zero,D.nil]
  join := by
    intro n m t i h
    rw [←pow_mul] at h
    dsimp only
    rw [mul_add,←pow_mul,D.join _ _ _ _ h]

theorem group_first (a : firstState D x) (l : 0 < d) :
    firstState (grouped D l) x := fun _ => a _

theorem group_word (a : firstState D x) (l : 0 < d) (o : Q → Bool) :
    readerWord (grouped D l) x o = readerWord D x o := by
  funext n
  exact congrArg o (scan_padding a (Nat.lt_pow_self D.large n) (Nat.le_mul_of_pos_left n l))

theorem scan_zero (D : Reader Q) (n m : ℕ) :
    D.scan (n+m) 0 = D.scan n 0 ∘ D.scan m 0 := by
  simpa only [mul_zero,zero_add] using D.join n m 0 0 (pow_pos (positive_base D) _)

theorem settle_at (v : D.scan n 0 = D.scan (n+d) 0) (l : 0 < d) :
    ∃ j, ∃ u : 0 < j, settled (grouped D u) := by
  let j := d*(n+1)
  have p : 0 < j := Nat.mul_pos l (Nat.succ_pos _)
  have z : n ≤ j := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ l)
  have r (k : ℕ) : D.scan (j+d*k) 0 = D.scan j 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      refine Eq.trans ?_ ih
      obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (z.trans (Nat.le_add_right j (d*k)))
      rw [e,show n+m+d=n+d+m by omega,scan_zero D (n+d) m,←v,←scan_zero]
  refine ⟨j,p,fun m h => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  change D.scan (j*(1+k)) 0 = D.scan (j*1) 0
  rw [mul_add,mul_one,show j*k=d*((n+1)*k) from Nat.mul_assoc _ _ _,r]

theorem settled_group [Finite Q] (D : Reader Q) :
    ∃ d, ∃ l : 0 < d, settled (grouped D l) := by
  have q {a b : ℕ} (t : a < b) (w : D.scan a 0 = D.scan b 0) :
      ∃ d, ∃ l : 0 < d, settled (grouped D l) := by
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le t.le
    rw [e] at w
    exact settle_at w (by omega)
  obtain ⟨i,j,h,a⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => D.scan k 0)
  exact (lt_or_gt_of_ne h).elim (fun l => q l a) (fun l => q l a.symm)
end
end Lens

#print axioms Lens.group_base
#print axioms Lens.group_first
#print axioms Lens.group_word
#print axioms Lens.scan_zero
#print axioms Lens.settle_at
#print axioms Lens.settled_group
