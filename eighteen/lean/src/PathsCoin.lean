import Masses
import Deadlines

/-! Paired paths and the mass of a word after forgetting its
last hidden state. -/
namespace Eighteen
open Classical
noncomputable section
namespace Upper
open Finset BigOperators
variable {P : Plan} {s t : S} {h j : H} {x z : Bool}

theorem pushed (c : Done P) (D : Dist) (a : Toss) :
    totalMass (push c D a) =
      ∑ h : H, ∑ s : S, D h s * (∑ t : S, kernel P h s a t) := by
  have e (j) : (∑ t : S, push c D a j t) = ∑ h : H, send c h a.1 j *
      ∑ s : S, D h s * (∑ t : S, kernel P h s a t) := by
    unfold push
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [← mul_sum,sum_comm]
    simp_rw [← mul_sum]
  unfold totalMass
  simp_rw [e]
  rw [sum_comm]
  simp only [← sum_mul,send_sum,one_mul]

theorem input_sum (c : Done P) (D : Dist) (z : Bool) :
    totalMass (push c D (false,z)) + totalMass (push c D (true,z)) =
      quarter z * totalMass D := by
  rw [pushed,pushed,totalMass,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro h _
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← mul_add,← sum_add_distrib,fresh_sum c]
  exact mul_comm _ _

def path (c : Done P) : Word → Dist
  | [] => prepare P (initial P)
  | a::w => push c (path c w) a

def words (c : Done P) : Mass := fun w => totalMass (path c w)

theorem path_pos (c : Done P) (w : Word) (h : H) (s : S) :
    0 ≤ path c w h s := by
  induction w generalizing h s with
  | nil =>
    simp only [path,prepare,initial,mass,given,rho]
    positivity
  | cons a w ih =>
    rw [path,push]
    apply sum_nonneg
    intro i _
    apply mul_nonneg
    · unfold send;split <;> norm_num
    exact sum_nonneg (fun j _ => mul_nonneg (ih i j) (kernel_pos ..))

theorem path_stationary (c : Done P) (w : Word) :
    path c (w ++ [(false,false)]) + path c (w ++ [(false,true)]) +
    (path c (w ++ [(true,false)]) + path c (w ++ [(true,true)])) = path c w := by
  induction w with
  | nil => exact unchanged c
  | cons a w ih =>
    change push c (path c (w ++ [(false,false)])) a + push c (path c (w ++ [(false,true)])) a +
      (push c (path c (w ++ [(true,false)])) a + push c (path c (w ++ [(true,true)])) a) = _
    rw [← push_add,← push_add,← push_add,ih];rfl

theorem path_clock (c : Done P) (w : Word)
    (e : path c w h s ≠ 0) : worse (run hit reset w) (P.state s) := by
  induction w generalizing h s with
  | nil =>
    exact ⟨Nat.zero_le _,(c.state h s).1.1.1.tail⟩
  | cons a w ih =>
    rw [path,push] at e
    obtain ⟨i,_,y⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨j,_,u⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul y)
    have t := ih (h:=i) (s:=j) (left_ne_zero_of_mul u)
    have b := right_ne_zero_of_mul u
    have g : P.edge i j a.1 a.2 s ≠ 0 := by
      intro k
      simp [kernel,edge,k] at b
    exact (t.step (run_tail (s:=reset) (by decide) hit w) (hit a)).trans (c.legal g)

theorem ready (c : Done P) : Bound (words c) hit 18 := by
  intro w l u
  unfold words totalMass at u
  obtain ⟨h,_,k⟩ := exists_ne_zero_of_sum_ne_zero u.ne'
  obtain ⟨s,_,v⟩ := exists_ne_zero_of_sum_ne_zero k
  exact enough l (path_clock c w (h:=h) (s:=s) v) (c.state h s).1.1

end Upper
end
end Eighteen
