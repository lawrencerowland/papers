import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.PushNeg
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators

/- Each row is a display, P is its set of places, I the set of switches.
   For a red set X the pattern consists of those places fed by X.
   An offer is a pattern which must recur when i alone is red, for each i. -/
namespace LampCost

variable {R P I : Type} [Fintype R] [Fintype P] [Fintype I]
  [DecidableEq P] [DecidableEq I]

def pattern (t : R → P → I) (r : R) (X : Finset I) : Finset P :=
  univ.filter fun p => t r p ∈ X

def bank (t : R → P → I) (r : R) : Finset I :=
  univ.image (t r)

def fibre (t : R → P → I) (r : R) (i : I) : Finset P :=
  univ.filter fun p => t r p = i

def Meets (t : R → P → I) (F : Finset (Finset P)) : Prop :=
  ∀ i : I, ∀ A ∈ F, ∃ r, fibre t r i = A

def Balanced (F : Finset (Finset P)) : Prop :=
  ∀ A ∈ F, Aᶜ ∈ F

def Covers (t : R → P → I) (C : Finset R) : Prop :=
  ∀ i, ∃ r ∈ C, i ∈ bank t r

theorem balanceSum (F : Finset (Finset P)) (com : Balanced F)
    (f : Finset P → ℕ) (m : ℕ) (h : ∀ A, f A + f Aᶜ = m) :
    2 * ∑ A ∈ F, f A = F.card * m := by
  have eq : (∑ A ∈ F, f Aᶜ) = ∑ A ∈ F, f A := by
    apply sum_bij (fun A _ => Aᶜ) (fun A hA => com A hA)
    · intro a _ b _ hab
      simpa using congrArg (fun S : Finset P => Sᶜ) hab
    · intro b hb
      exact ⟨bᶜ, com b hb, compl_compl b⟩
    · intro; intros; rfl
  calc
    _ = (∑ A ∈ F, f A) + ∑ A ∈ F, f Aᶜ := by rw [eq, two_mul]
    _ = _ := by rw [← sum_add_distrib]; exact sum_const_nat (fun i _ => h i)

theorem sumCovered (t : R → P → I) (F : Finset (Finset P)) (hit : Meets t F)
    (f : Finset P → ℕ) :
    Fintype.card I * ∑ A ∈ F, f A ≤ ∑ r, ∑ i, f (fibre t r i) := by
  rw [sum_comm]
  have per (i : I) : (∑ A ∈ F, f A) ≤ ∑ r, f (fibre t r i) := by
    calc
      _ ≤ ∑ A ∈ F, ∑ r ∈ univ.filter (fun r => fibre t r i = A), f (fibre t r i) := by
        refine sum_le_sum ?_
        intro A hA
        obtain ⟨r,hr⟩ := hit i A hA
        have b : r ∈ univ.filter (fun z => fibre t z i = A) := mem_filter.mpr ⟨mem_univ _,hr⟩
        exact (congrArg f hr).symm.le.trans (single_le_sum (f:= fun r => f (fibre t r i)) (fun _ _ => Nat.zero_le _) b)
      _ ≤ ∑ A : Finset P, ∑ r ∈ univ.filter (fun r => fibre t r i = A), f (fibre t r i) :=
        sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = _ := sum_fiberwise _ _ _
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s:= (univ : Finset I)) (fun i _ => per i))

theorem perRow (t : R → P → I) (r : R) :
    (∑ i, (fibre t r i).card) = Fintype.card P := by
  simpa [fibre] using sum_card_fiberwise_eq_card_filter univ univ (t r)

theorem sizeBound (t : R → P → I) (F : Finset (Finset P)) (com : Balanced F)
    (hit : Meets t F) (hd : 0 < Fintype.card P) :
    Fintype.card I * F.card ≤ 2 * Fintype.card R := by
  have pair := balanceSum F com Finset.card (Fintype.card P)
      (fun A => by rw [add_comm,card_compl_add_card])
  have space := sumCovered t F hit Finset.card
  simp only [perRow, sum_const, card_univ, smul_eq_mul] at space
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = 2 * (Fintype.card I * ∑ A ∈ F, A.card) := by rw [mul_assoc,← pair];ring
    _ ≤ 2 * (Fintype.card R * Fintype.card P) := Nat.mul_le_mul_left 2 space
    _ = _ := (mul_assoc ..).symm

/- Assign a cost to a word, truncating the empty and full cases. -/
def weight (A : Finset P) := min (Fintype.card P - 2) (A.card - 1)

theorem pairWeight (A : Finset P) :
    weight A + weight Aᶜ = Fintype.card P - 2 := by
  have := card_compl_add_card A
  unfold weight
  omega

theorem rowUpper (t : R → P → I) (r : R) :
    (∑ i, weight (fibre t r i)) + (bank t r).card ≤ Fintype.card P := by
  have e : bank t r = univ.filter (fun i => 0 < (fibre t r i).card) := by
    ext i
    simp [bank,fibre,card_pos,Finset.Nonempty]
  rw [e,card_filter,← sum_add_distrib,← perRow t r]
  apply sum_le_sum
  intro i _
  unfold weight
  split <;> omega

theorem rowTwo (t : R → P → I) (r : R) (hd : 2 ≤ Fintype.card P) :
    (∑ i, weight (fibre t r i)) ≤ Fintype.card P - 2 := by
  by_cases h : 2 ≤ (bank t r).card
  · have := rowUpper t r
    omega
  have ne : 0 < Fintype.card P := by omega
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp ne
  have hp : t r p ∈ bank t r := mem_image_of_mem _ (mem_univ _)
  have h1 : (bank t r).card ≤ 1 := by omega
  rw [sum_eq_single (t r p)]
  · exact min_le_left _ _
  · intro i _ hi
    have z : fibre t r i = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro s hs
      have hh : i ∈ bank t r := mem_image.mpr ⟨s,mem_univ _,(mem_filter.mp hs).2⟩
      exact hi (card_le_one.mp h1 i hh (t r p) hp)
    simp [z,weight]
  · simp


theorem coverRows (t : R → P → I) (C : Finset R) (covers : Covers t C)
    (hd : 2 ≤ Fintype.card P) :
    (∑ r, ∑ i, weight (fibre t r i)) + Fintype.card I ≤
      Fintype.card R * (Fintype.card P - 2) + 2*C.card := by
  classical
  have cov : C.biUnion (bank t) = univ := by
    exact eq_univ_iff_forall.mpr (fun i => mem_biUnion.mpr (covers i))
  have count : Fintype.card I ≤ ∑ r ∈ C, (bank t r).card := by
    rw [←card_univ,←cov]
    exact card_biUnion_le
  have per (r : R) (_ : r ∈ (univ : Finset R)) :
      (∑ i, weight (fibre t r i)) + (if r ∈ C then (bank t r).card else 0)
        ≤ (Fintype.card P - 2) + (if r ∈ C then 2 else 0) := by
    by_cases b : r ∈ C
    · have := rowUpper t r
      simp only [if_pos b]
      omega
    · simpa only [if_neg b] using Nat.add_le_add_right (rowTwo t r hd) 0
  have total := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_ite_mem,sum_ite_mem] at total
  simp only [univ_inter, sum_const, card_univ, smul_eq_mul] at total
  rw [Nat.mul_comm 2]
  exact le_trans (Nat.add_le_add_left count _) total

theorem weightedLower (t : R → P → I) (F : Finset (Finset P))
    (com : Balanced F) (hit : Meets t F) (hd : 2 ≤ Fintype.card P)
    (C : Finset R) (covers : Covers t C) :
    Fintype.card I * F.card * (Fintype.card P - 2) + 2*Fintype.card I ≤
      2*Fintype.card R * (Fintype.card P - 2) + 4*C.card := by
  have pair := balanceSum F com weight (Fintype.card P - 2) pairWeight
  have space := sumCovered t F hit weight
  have limit := coverRows t C covers hd
  calc
    _ = 2*(Fintype.card I * (∑ A ∈ F, weight A) + Fintype.card I) := by
         rw [mul_assoc (Fintype.card I) F.card,← pair]; ring
    _ ≤ 2*(Fintype.card R * (Fintype.card P - 2) + 2*C.card) :=
         Nat.mul_le_mul_left 2 ((Nat.add_le_add_right space _).trans limit)
    _ = _ := by ring

end LampCost

#print axioms LampCost.balanceSum
#print axioms LampCost.sumCovered
#print axioms LampCost.perRow
#print axioms LampCost.sizeBound
#print axioms LampCost.pairWeight
#print axioms LampCost.rowUpper
#print axioms LampCost.rowTwo
#print axioms LampCost.coverRows
#print axioms LampCost.weightedLower
