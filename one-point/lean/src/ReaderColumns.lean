import GroupDigits
import TableTests
/-! Compressed transformations use one extra zero before and after the input. This accounts for machines whose zero digit is not the identity. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}
variable {D : Reader Q}

def zeroDigit (D : Reader Q) := D.scan 1 0
def compressed (D : Reader Q) (n : ℕ+) : Q → Q :=
  fun x => zeroDigit D (pass D (zeroDigit D x) n.val)

theorem settled_twice (l : settled D) (x : Q) :
    zeroDigit D (zeroDigit D x) = zeroDigit D x := by
  have z := l (1+1) (by decide)
  rw [scan_zero D 1 1] at z
  exact congrFun z x

theorem settled_start (l : settled D) (x : Q) : firstState D (zeroDigit D x) := by
  intro n
  by_cases h : n=0
  · rw [h,D.nil];rfl
  rw [l _ (Nat.pos_of_ne_zero h)]
  exact settled_twice l x

theorem compressed_start (l : settled D) (n : ℕ+) (x : Q) :
    firstState D (compressed D n x) := settled_start l _

theorem pass_zeros (l : settled D) (a : firstState D x) (u : 0 < n) (t : ℕ) :
    pass D x (D.base^n*t) = zeroDigit D (pass D x t) := by
  have e := aligned_read a (pow_pos (positive_base D) n) t
  rw [Nat.add_zero,l n u] at e
  exact e

theorem compressed_action (l : settled D) (a : firstState D x)
    {m : ℕ+} (z : D.base^(i+1) ∣ m.val) :
    pass D x (i+m.val) = pass D (compressed D m x) i := by
  obtain ⟨t,h⟩ := z
  have y : compressed D m x = zeroDigit D (pass D x t) := by
    unfold compressed
    rw [show zeroDigit D x = x from a 1,h,pass_zeros l a (Nat.succ_pos _),settled_twice l]
  rw [read_short (compressed_start l m x) (Nat.lt_pow_self D.large i),h,
    Nat.add_comm i,pow_succ,Nat.mul_assoc,aligned_read a (Nat.lt_pow_self D.large i),
    y]
  have g := pass_zeros l a (by decide : 0 < 1) t
  rw [pow_one] at g
  rw [g]

theorem compressed_table (l : settled D) : separatedAt D.base (compressed D) := by
  refine ⟨D.large,fun n => ⟨n.val+1,fun t w => ?_⟩,fun n k => ?_⟩
  · funext x
    change zeroDigit D (pass D (zeroDigit D x) (n.val+t.val)) =
      zeroDigit D (pass D (zeroDigit D (compressed D t x)) n.val)
    rw [compressed_action l (settled_start l x) w]
    have v : compressed D t (zeroDigit D x) = zeroDigit D (compressed D t x) := by
      simp only [compressed,settled_twice l]
    rw [v]
  · let t : ℕ+ := ⟨D.base^(k+1)*n.val,Nat.mul_pos (pow_pos (positive_base D) _) n.property⟩
    refine ⟨t,dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ k)) _,?_⟩
    funext x
    change zeroDigit D (pass D (zeroDigit D x) (D.base^(k+1)*n.val)) = _
    rw [pass_zeros l (settled_start l x) (Nat.succ_pos _),settled_twice l]
    rfl
end
end Lens

#print axioms Lens.settled_twice
#print axioms Lens.settled_start
#print axioms Lens.compressed_start
#print axioms Lens.pass_zeros
#print axioms Lens.compressed_action
#print axioms Lens.compressed_table
