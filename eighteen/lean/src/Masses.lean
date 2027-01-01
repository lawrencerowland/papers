import Balances

/-! Propagation of an unnormalised distribution. Observing just
the output restores the prescribed clock law in each new record. -/
namespace Eighteen
open Classical
noncomputable section
namespace Upper
open Finset BigOperators
variable {P : Plan} {s t : S} {h j : H} {x z : Bool}

abbrev Dist := H → S → ℝ
abbrev Mix := H → ℝ

def totalMass (D : Dist) := ∑ h : H, ∑ s : S, D h s
def prepare (P : Plan) (f : Mix) : Dist := fun h s => f h * given P h s

def push (c : Done P) (D : Dist) (a : Toss) : Dist :=
  fun j t => ∑ h : H, send c h a.1 j * ∑ s : S, D h s * kernel P h s a t

def byBit (c : Done P) (f : Mix) (x : Bool) : Mix :=
  fun j => ∑ h : H, f h * quarter x * send c h x j

theorem push_add (c : Done P) (D E : Dist) (a : Toss) :
    push c (D+E) a = push c D a + push c E a := by
  funext j t
  simp only [push,Pi.add_apply,add_mul,sum_add_distrib,mul_add]

theorem mass_add (D E : Dist) : totalMass (D+E) = totalMass D + totalMass E := by
  simp only [totalMass,Pi.add_apply,sum_add_distrib]

theorem prep_add (P : Plan) (f g : Mix) :
    prepare P (f+g) = prepare P f + prepare P g := by
  funext h s
  simp only [prepare,Pi.add_apply,add_mul]

theorem prepared (c : Done P) (f : Mix) :
    totalMass (prepare P f) = ∑ h : H, f h := by
  simp only [prepare,totalMass,← mul_sum,given_sum c,mul_one]

theorem conditioned (c : Done P) (f : Mix) (x : Bool) :
    push c (prepare P f) (x,false) + push c (prepare P f) (x,true) =
      prepare P (byBit c f x) := by
  funext j t
  simp only [push,prepare,byBit,Pi.add_apply]
  rw [← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro h _
  rw [← mul_add,← sum_add_distrib]
  simp only [mul_assoc (f h),← mul_add,← mul_sum,output_sum c]
  by_cases e : go c h x = j
  · rw [e];ring
  · simp [send,e]

theorem byBit_sum (c : Done P) (f : Mix) (x : Bool) :
    (∑ j : H, byBit c f x j) = quarter x * ∑ h : H, f h := by
  unfold byBit
  rw [sum_comm]
  simp only [← mul_sum,send_sum,mul_one,← sum_mul]
  exact mul_comm _ _

theorem first_law (c : Done P) :
    byBit c (initial P) false + byBit c (initial P) true = initial P := by
  funext j
  simp only [byBit,Pi.add_apply,← sum_add_distrib]
  exact invariant c j

theorem unchanged (c : Done P) :
    let D := prepare P (initial P)
    push c D (false,false) + push c D (false,true) +
    (push c D (true,false) + push c D (true,true)) = D := by
  dsimp only
  rw [conditioned,conditioned,← prep_add,first_law]

end Upper
end
end Eighteen
