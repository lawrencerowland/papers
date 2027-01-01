import Equations

/-! The initial record distribution, the conditional clock law
and one step of the labelled Markov machine. -/
namespace Eighteen
open Classical
noncomputable section
namespace Upper
open Finset BigOperators
variable {P : Plan} {s t : S} {h j : H} {x z : Bool}

def initial (P : Plan) (h : H) := mass P h / 64
def given (P : Plan) (h : H) (s : S) := rho P h s / 3000000
def send (c : Done P) (h : H) (x : Bool) (j : H) : ℝ := if go c h x = j then 1 else 0
def kernel (P : Plan) (h : H) (s : S) (a : Toss) (t : S) :=
  edge P h s a.1 a.2 t / (4*rho P h s)

theorem initial_sum (c : Done P) : (∑ h : H, initial P h) = 1 := by
  have g := congrArg Nat.cast (α:=ℕ) (β:=ℝ) c.mass
  unfold initial mass
  rw [← sum_div,← count_sum,g]
  norm_num

theorem given_sum (c : Done P) (h : H) : (∑ s : S, given P h s) = 1 := by
  have g := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (c.record h).2.1
  unfold given rho
  rw [← sum_div,← count_sum,g]
  norm_num

theorem send_sum (c : Done P) (h : H) (x : Bool) : (∑ j : H, send c h x j) = 1 := by
  simp [send]

theorem given_pos (c : Done P) (h : H) (s : S) : 0 < rho P h s :=
  Nat.cast_pos.mpr (c.state h s).1.2

theorem kernel_pos (P : Plan) (h : H) (s : S) (a : Toss) (t : S) :
    0 ≤ kernel P h s a t := by unfold kernel edge rho; positivity

theorem fresh_sum (c : Done P) (h : H) (s : S) (z : Bool) :
    ∑ t : S, (kernel P h s (false,z) t + kernel P h s (true,z) t) = quarter z := by
  have r := (given_pos c h s).ne'
  simp only [kernel,← add_div,← sum_div,c.outflow]
  unfold quarter
  field_simp
  ring

theorem send_eq (c : Done P) (h : H) (j : H) (x : Bool) :
    (through P h j x : ℝ) = mass P h * weight x * send c h x j := by
  simp [through,send,Fin.ext_iff,go,mass,as_weight]

theorem invariant (c : Done P) (j : H) :
    (∑ h : H, (initial P h * quarter false * send c h false j +
      initial P h * quarter true * send c h true j)) = initial P j := by
  have k := (c.record j).1.2
  rw [stable,beq_iff_eq] at k
  have u := congrArg Nat.cast (α:=ℕ) (β:=ℝ) k
  rw [count_sum,Nat.cast_mul] at u
  simp only [Nat.cast_add,send_eq c] at u
  calc
    _ = (∑ h : H, (mass P h * weight false * send c h false j +
        mass P h * weight true * send c h true j)) / 256 := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      unfold initial quarter;ring
    _ = _ := by rw [u];unfold initial mass;norm_num;ring

theorem output_sum (c : Done P) (h : H) (t : S) (x : Bool) :
    (∑ s : S, given P h s * (kernel P h s (x,false) t + kernel P h s (x,true) t)) =
      quarter x * given P (go c h x) t := by
  calc
    _ = (∑ s : S, (edge P h s x false t + edge P h s x true t)) / 12000000 := by
      rw [sum_div]
      apply sum_congr rfl
      intro s _
      have r := (given_pos c h s).ne'
      simp only [kernel,given]
      field_simp
      ring
    _ = _ := by rw [c.inflow];unfold given quarter;ring

end Upper
end
end Eighteen
