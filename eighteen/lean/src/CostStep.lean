import LowerPolicy

/-! Use the iid input only after splitting on the paired past.
No conditioning on a null history is needed. -/
namespace Eighteen
open Classical
noncomputable section
namespace Lower
variable {N : ℕ} {T : ℕ → Row} {p : Mass} {w : Word} {n : ℕ}

def charge (T : ℕ → Row) (p : Mass) (w : Word) :=
  p w * (capital T w:ℝ) + p w * payment T (w.map Prod.fst)

theorem paid (T : ℕ → Row) (h : Law quarter quarter p) (b : Bound p hit 17)
    (l : 17 ≤ w.length) (x z : Bool) :
    charge T p ((x,z)::w) ≤ p ((x,z)::w) * best T (bettor T w) (reading w) z := by
  rw [charge,← mul_add,add_comm (capital _ _:ℝ)]
  rcases (h.nonneg ((x,z)::w)).eq_or_lt with q|q
  · rw [← q,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ q.le
  change (stake (bettor T w) x:ℝ) + (value (T (next (bettor T w) x))
    (advance (reading w) (x || z)):ℝ) ≤ _
  have y := needed h b (by simp;omega) q
  exact_mod_cast affordable T (bettor T w) (reading w) x z y

theorem conditional (T : ℕ → Row) (h : Law quarter quarter p)
    (b : Bound p hit 17) (l : 17 ≤ w.length) (z : Bool) :
    charge T p ((false,z)::w) + charge T p ((true,z)::w) ≤
      quarter z * p w * best T (bettor T w) (reading w) z := by
  have t := add_le_add (paid T h b l false z) (paid T h b l true z)
  rwa [← add_mul,h.fresh] at t

theorem drift (d : 0 < N) (k : Table T N) (h : Law quarter quarter p)
    (b : Bound p hit 17) (l : 17 ≤ w.length) :
    branches (charge T p) w + p w * 16 ≤ p w * (capital T w:ℝ) + p w * (offset:ℝ) := by
  let i := best T (bettor T w) (reading w)
  have y : p w * (3*(i false:ℝ) + i true + 64) ≤ p w * (4*((capital T w:ℝ)+offset)) := by
    rcases (h.nonneg w).eq_or_lt with x|x
    · rw [← x,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ x.le
    exact_mod_cast price d k w (needed h b l x)
  have r := conditional T h b l false
  have s := conditional T h b l true
  dsimp only [i] at y
  norm_num [quarter,weight] at r s
  unfold branches
  linarith only [r,s,y]

end Lower
end
end Eighteen
