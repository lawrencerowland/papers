import PathsCoin
import Accounting
import Checked18

/-! The hidden distribution after *any* finite output history.
The input law is fresh even after seeing both streams. -/
namespace Eighteen
open Classical
noncomputable section
namespace Upper
open Finset BigOperators
variable {P : Plan} {s t : S} {h j : H} {x z : Bool}

theorem over_sum {α : Type} [Fintype α] (bs : List Bool) (f : α → Mass) :
    marginal bs (fun w => ∑ i, f i w) = ∑ i, marginal bs (f i) := by
  induction bs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [marginal,← sum_add_distrib]
    exact ih (fun i w => f i ((x,false)::w) + f i ((x,true)::w))

theorem over_mul (bs : List Bool) (a : ℝ) (f : Mass) :
    marginal bs (fun w => a * f w) = a * marginal bs f := by
  induction bs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [marginal,marginal,← ih]
    congr 1;funext;ring

theorem over_mul' (bs : List Bool) (a : ℝ) (f : Mass) :
    marginal bs (fun w => f w * a) = marginal bs f * a := by
  simpa only [mul_comm a] using over_mul bs a f

def view (c : Done P) (bs : List Bool) : Dist :=
  fun h s => marginal bs (fun w => path c w h s)

theorem observed (c : Done P) (bs : List Bool) :
    marginal bs (words c) = totalMass (view c bs) := by
  unfold words totalMass view
  simp_rw [over_sum]

theorem update (c : Done P) (x : Bool) (bs : List Bool) :
    view c (x::bs) = push c (view c bs) (x,false) + push c (view c bs) (x,true) := by
  funext j t
  simp only [view,marginal,Pi.add_apply,path,push]
  rw [marginal.add]
  simp_rw [over_sum,over_mul,over_sum,over_mul']

theorem posterior (c : Done P) (bs : List Bool) :
    ∃ f : Mix, view c bs = prepare P f ∧ (∑ h, f h) = product quarter bs := by
  induction bs with
  | nil => exact ⟨_,rfl,initial_sum c⟩
  | cons x xs ih =>
    obtain ⟨f,a,u⟩ := ih
    refine ⟨byBit c f x,?_,?_⟩
    · rw [update,a,conditioned]
    · rw [byBit_sum,u,product]

theorem process (c : Done P) : Law quarter quarter (words c) := by
  constructor
  · change totalMass (prepare P (initial P)) = 1
    rw [prepared c,initial_sum c]
  · intro w
    unfold words totalMass
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => path_pos ..
  · intro w
    unfold words
    rw [← mass_add,← mass_add,← mass_add,path_stationary]
  · intro w z
    exact input_sum c (path c w) z
  · intro xs
    obtain ⟨_,a,u⟩ := posterior c xs
    rw [observed,a,prepared c,u]

theorem eighteen : ∃ p, Law quarter quarter p ∧ Bound p hit 18 :=
  ⟨_,process complete,ready complete⟩

end Upper
end
end Eighteen
