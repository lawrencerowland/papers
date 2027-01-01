import CostStep
import Checked17
import Mathlib.Data.Real.Archimedean

/-! The verified bettor would force a negative expected potential.
This proves impossibility at seventeen, still allowing random output. -/
namespace Eighteen
open Classical
noncomputable section
namespace Lower
variable {N : ℕ} {T : ℕ → Row} {p : Mass} {w : Word} {n : ℕ}

def reserve (T : ℕ → Row) (p : Mass) (n : ℕ) :=
  total n (fun w => p w * (capital T w:ℝ))

theorem decreases (d : 0 < N) (k : Table T N) (h : Law quarter quarter p)
    (b : Bound p hit 17) (l : 17 ≤ n) :
    reserve T p (n+1) + 16 ≤ reserve T p n := by
  have r := total.mono (p:=fun w => branches (charge T p) w + p w * 16)
    (r:=fun w => p w * (capital T w:ℝ) + p w * (offset:ℝ))
    n (fun _ e => drift d k h b (l.trans_eq e.symm))
  rw [total.add,total.add,total.times n p 16,total.times n p (offset:ℝ),
    total.normalized n h,one_mul,one_mul] at r
  have a : total n (branches (charge T p)) = reserve T p (n+1) + (offset:ℝ) := by
    change total (n+1) (fun w => p w * (capital T w:ℝ) +
        p w * payment T (w.map Prod.fst)) = _
    rw [total.add,total.neutral n h (payment T) _ (balance d k)]
    rfl
  rw [a] at r
  change reserve T p (n+1) + (offset:ℝ) + 16 ≤ reserve T p n + offset at r
  linarith

theorem impossible (d : 0 < N) (k : Table T N) (h : Law quarter quarter p) :
    ¬Bound p hit 17 := by
  intro b
  have q (i : ℕ) : reserve T p (17+i) + (i:ℝ)*16 ≤ reserve T p 17 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,Nat.add_succ]
      linarith [decreases d k h b (n:=17+i) (by omega)]
  obtain ⟨n,c⟩ := exists_nat_gt (reserve T p 17)
  have r : 0 ≤ reserve T p (17+n) :=
    total.pos _ (fun w => mul_nonneg (h.nonneg w) (Nat.cast_nonneg _))
  linarith [q n,Nat.cast_nonneg (α:=ℝ) n]

theorem no_seventeen (h : Law quarter quarter p) : ¬Bound p hit 17 :=
  impossible (by decide : 0 < 2517) passed h

end Lower
end
end Eighteen
