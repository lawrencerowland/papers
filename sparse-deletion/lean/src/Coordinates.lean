import Means
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
variable {α : Type*}

abbrev Vec (r : ℕ) := Fin r → ℕ
abbrev Pick (r : ℕ) := Fin r → Bool
abbrev Sample (r L : ℕ) := Fin r → Fin L

def put (a : α) (t : Fin r → α) : Fin (r+1) → α :=
  Fin.cons (α:=fun _ => α) a t

theorem first (a : α) (t : Fin r → α) : put a t 0 = a := Fin.cons_zero _ _

theorem later (a : α) (t : Fin r → α) (i : Fin r) : put a t i.succ = t i :=
  Fin.cons_succ _ _ _

def rest (t : Fin (r+1) → α) := fun i : Fin r => t i.succ

theorem complete (t : Fin (r+1) → α) : put (t 0) (rest t) = t := by
  funext i
  cases i using Fin.cases with
  | zero => exact first _ _
  | succ i => exact later _ _ _

def pairUp (α : Type*) (r : ℕ) : (Fin r → α) × α ≃ (Fin (r+1) → α) where
  toFun := fun p => put p.2 p.1
  invFun := fun t => (rest t,t 0)
  left_inv := by
    rintro ⟨t,a⟩
    exact Prod.ext (funext fun i => later a t i) (first a t)
  right_inv := complete

theorem mean_cons [Fintype α] (g : (Fin (r+1) → α) → ℝ) :
    mean g = mean (fun t => mean (fun a => g (put a t))) := by
  rw [← mean_reindex (pairUp α r) g,mean_pairs]
  rfl

theorem prod_cons (g : Pick (r+1) → ℝ) :
    (∏ e, g e) = (∏ v, g (put true v)) * ∏ v, g (put false v) := by
  rw [← Equiv.prod_comp (pairUp Bool r) g,Fintype.prod_prod_type]
  change (∏ v, ∏ b, g (put b v)) = _
  simp only [Fintype.prod_bool,Finset.prod_mul_distrib]

def shift (a : Vec r) (x : Sample r L) : Vec r := fun i => a i + (x i).val

theorem shift_cons (b : ℕ) (a : Vec r) (j : Fin L) (x : Sample r L) :
    shift (put b a) (put j x) = put (b+j.val) (shift a x) := by
  funext i
  cases i using Fin.cases <;> simp only [shift,first,later]

def empty (r : ℕ) : Pick r := fun _ => false

def total (v : Vec r) (e : Pick r) : ℕ := ∑ i, if e i then v i else 0

theorem first_total (b : ℕ) (v : Vec r) (f : Bool) (e : Pick r) :
    total (put b v) (put f e) = (if f then b else 0) + total v e := by
  simp only [total, Fin.sum_univ_succ,first,later]

theorem empty_total (v : Vec r) : total v (empty r) = 0 := by simp [total,empty]

theorem empty_cons : put false (empty r) = empty (r+1) := complete (empty _)

theorem active {e : Pick r} (u : e ≠ empty r) : ∃ i, e i = true := by
  by_contra! h
  apply u
  funext i
  exact Bool.eq_false_iff.mpr (h i)

theorem shift_limit (a : Vec r) (e : Pick r) (x : Sample r L) :
    total a e ≤ total (shift a x) e ∧ total (shift a x) e ≤ total a e + r * L := by
  unfold total
  constructor
  · apply Finset.sum_le_sum
    intro i _
    simp only [shift]
    split <;> omega
  have z : r*L = ∑ _i : Fin r, L := by simp
  rw [z,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := (x i).isLt
  simp only [shift]
  split <;> omega

end FiniteSums

#print axioms FiniteSums.first
#print axioms FiniteSums.later
#print axioms FiniteSums.complete
#print axioms FiniteSums.mean_cons
#print axioms FiniteSums.prod_cons
#print axioms FiniteSums.shift_cons
#print axioms FiniteSums.first_total
#print axioms FiniteSums.empty_total
#print axioms FiniteSums.empty_cons
#print axioms FiniteSums.active
#print axioms FiniteSums.shift_limit
