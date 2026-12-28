import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}

/- Equal weights on a finite set. Positivity of the cardinality
   is required whenever the average of a constant is used. -/
def mean (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

variable {f g : ι → ℝ}

theorem mean_congr (e : ∀ i, f i = g i) : mean f = mean g := congrArg mean (funext e)

theorem mean_reindex (e : ι ≃ κ) (g : κ → ℝ) : mean (fun x => g (e x)) = mean g := by
  unfold mean
  rw [Equiv.sum_comp,Fintype.card_congr e]

theorem mean_mono (h : ∀ i, f i ≤ g i) : mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem mean_nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f := by
  exact div_nonneg (Finset.sum_nonneg (fun i _ => h i)) (by positivity)

theorem mean_const [Nonempty ι] (b : ℝ) : mean (fun _ : ι => b) = b := by
  have c : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem mean_add (f g : ι → ℝ) : mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean,Finset.sum_add_distrib,add_div]

theorem mean_sub (f g : ι → ℝ) : mean (fun i => f i - g i) = mean f - mean g := by
  simp only [mean,Finset.sum_sub_distrib,sub_div]

theorem mean_mul (a : ℝ) (g : ι → ℝ) : mean (fun i => a * g i) = a * mean g := by
  simp only [mean,← Finset.mul_sum,mul_div_assoc]

theorem mean_le [Nonempty ι] (h : ∀ i, f i ≤ b) : mean f ≤ b :=
  (mean_mono h).trans_eq (mean_const _)

theorem le_mean [Nonempty ι] (h : ∀ i, a ≤ f i) : a ≤ mean f :=
  (mean_const _).symm.trans_le (mean_mono h)

theorem attained [Nonempty ι] (f : ι → ℝ) : ∃ i, mean f ≤ f i := by
  obtain ⟨i,_,p⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  exact ⟨i,mean_le (fun j => p j (Finset.mem_univ _))⟩

theorem mean_sq [Nonempty ι] (f : ι → ℝ) : (mean f)^2 ≤ mean (fun i => (f i)^2) := by
  have e := mean_mono (f:=fun i => (2*mean f)*f i - (mean f)^2)
    (g:=fun i => (f i)^2) (fun i => by dsimp only; nlinarith [sq_nonneg (f i - mean f)])
  rw [mean_sub,mean_mul,mean_const] at e
  nlinarith

theorem mean_switch (w : ι → κ → ℝ) :
    mean (fun i => mean (w i)) = mean (fun j => mean (fun i => w i j)) := by
  simp only [mean,← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]

theorem mean_pairs (w : ι × κ → ℝ) :
    mean w = mean (fun i => mean (fun j => w (i,j))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  rw [div_mul_eq_div_div,div_right_comm]
  
theorem mean_sum (w : ι → κ → ℝ) :
    mean (fun i => ∑ j, w i j) = ∑ j, mean (fun i => w i j) := by
  simp only [mean,← Finset.sum_div]
  rw [Finset.sum_comm]

end FiniteSums

#print axioms FiniteSums.mean_congr
#print axioms FiniteSums.mean_reindex
#print axioms FiniteSums.mean_mono
#print axioms FiniteSums.mean_nonneg
#print axioms FiniteSums.mean_const
#print axioms FiniteSums.mean_add
#print axioms FiniteSums.mean_sub
#print axioms FiniteSums.mean_mul
#print axioms FiniteSums.mean_le
#print axioms FiniteSums.le_mean
#print axioms FiniteSums.attained
#print axioms FiniteSums.mean_sq
#print axioms FiniteSums.mean_switch
#print axioms FiniteSums.mean_pairs
#print axioms FiniteSums.mean_sum
