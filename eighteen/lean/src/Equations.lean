import UpperCheck
import Question
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Interpret the integer test using ordinary finite sums.
H indexes the output records and S the clocks. -/
namespace Eighteen
open Classical
noncomputable section
namespace Upper
open Finset BigOperators

abbrev H := Fin 7
abbrev S := Fin 40
variable {P : Plan} {s t : S} {h j : H} {x z : Bool}

theorem count_sum (f : ℕ → ℕ) (n : ℕ) :
    (count f n : ℝ) = ∑ i : Fin n, (f i.val:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i:ℝ))]
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,Nat.cast_add,ih,sum_range_succ]

theorem as_weight (b : Bool) : (mult b:ℝ) = weight b := by
  cases b <;> simp [weight,mult]

theorem Done.record (c : Done P) (h : H) :
    ((P.turn h false < 7 ∧ P.turn h true < 7) ∧ stable P h = true) ∧
    (count (P.r h) 40 = 3000000 ∧ ∀ s : S, testState P h s = true) := by
  have k := c.rows h h.isLt
  simp only [testRecord,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at k
  exact ⟨k.1.1,k.1.2,fun s => checkAll_spec k.2 s.isLt⟩

theorem Done.state (c : Done P) (h : H) (s : S) :
    (live 16 (P.state s) ∧ 0 < P.r h s) ∧
    (∀ z, sends P h s z = true) ∧ (∀ x, receives P h s x = true) ∧
    ∀ t : S, neighbours P h s t = true := by
  have k := (c.record h).2.2 s
  simp only [testState,Bool.and_eq_true,decide_eq_true_eq,liveTest_iff] at k
  refine ⟨k.1.1.1.1.1,?_,?_,fun t => checkAll_spec k.2 t.isLt⟩
  · rintro (_|_)
    · exact k.1.1.1.1.2
    · exact k.1.1.1.2
  · rintro (_|_)
    · exact k.1.1.2
    · exact k.1.2

theorem Done.legal (c : Done P) (v : P.edge h s x z t ≠ 0) :
    worse (advance (P.state s) (x != z)) (P.state t) := by
  have k := (c.state h s).2.2.2 t
  have e : permitted P h s t x z = true := by
    simp only [neighbours,Bool.and_eq_true] at k
    cases x <;> cases z
    · exact k.1.1.1
    · exact k.1.1.2
    · exact k.1.2
    · exact k.2
  simpa [permitted,worse,v] using e

def go (c : Done P) (h : H) (x : Bool) : H :=
  ⟨P.turn h x,by cases x; exact (c.record h).1.1.1; exact (c.record h).1.1.2⟩

def mass (P : Plan) (h : H) : ℝ := P.start h
def rho (P : Plan) (h : H) (s : S) : ℝ := P.r h s
def edge (P : Plan) (h : H) (s : S) (x z : Bool) (t : S) : ℝ := P.edge h s x z t

theorem Done.outflow (c : Done P) (h : H) (s : S) (z : Bool) :
    ∑ t : S, (edge P h s false z t + edge P h s true z t) = weight z * rho P h s := by
  have k := (c.state h s).2.1 z
  rw [sends,beq_iff_eq] at k
  have u := congrArg Nat.cast (α:=ℕ) (β:=ℝ) k
  simpa only [count_sum,Nat.cast_mul,Nat.cast_add,as_weight,edge,rho] using u

theorem Done.inflow (c : Done P) (h : H) (t : S) (x : Bool) :
    ∑ s : S, (edge P h s x false t + edge P h s x true t) =
      weight x * rho P (go c h x) t := by
  have k := (c.state h t).2.2.1 x
  rw [receives,beq_iff_eq] at k
  have u := congrArg Nat.cast (α:=ℕ) (β:=ℝ) k
  simpa only [count_sum,Nat.cast_mul,Nat.cast_add,as_weight,edge,rho,go] using u

end Upper
end
end Eighteen
