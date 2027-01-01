import Accounting
import Mathlib.MeasureTheory.Measure.Content
import Mathlib.Topology.Instances.Discrete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses

/-! Cylinders in the two-sided space. The newest entry of a block
is at i, the oldest at i+1-n. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory TopologicalSpace Topology

abbrev World := ℤ → Toss

def page (x : World) (i : ℤ) : ℕ → Word
  | 0 => []
  | n+1 => x i :: page x (i-1) n

def cyl (i : ℤ) (w : Word) : Set World := {x | page x i w.length = w}

variable {p : Mass} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}

@[simp] theorem page_len (x : World) (i : ℤ) (n : ℕ) : (page x i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [page,ih]

theorem page_last (x : World) (i : ℤ) (n : ℕ) :
    page x i (n+1) = page x i n ++ [x (i-n)] := by
  induction n generalizing i with
  | zero => simp [page]
  | succ n ih =>
    rw [page,ih,show i-1-(n:ℤ) = i-((n+1:ℕ):ℤ) by omega]
    conv => rhs;rw [page]
    rfl

@[simp] theorem cell_new : x ∈ cyl i (a::w) ↔ x i = a ∧ x ∈ cyl (i-1) w := by
  simp [cyl,page]

theorem cell_old : x ∈ cyl i (w++[a]) ↔ x ∈ cyl i w ∧ x (i-w.length) = a := by
  simp only [cyl,mem_setOf_eq,List.length_append,List.length_singleton,page_last]
  constructor
  · intro u
    simpa only [List.cons.injEq,and_true] using List.append_inj u (page_len _ _ _)
  · rintro ⟨e,h⟩
    rw [e,h]

theorem clopen (i : ℤ) (w : Word) : IsClopen (cyl i w) := by
  induction w generalizing i with
  | nil =>
    rw [show cyl i [] = univ by ext; simp [cyl,page]]
    exact isClopen_univ
  | cons a w ih =>
    have e : cyl i (a::w) = (fun x : World => x i) ⁻¹' {a} ∩ cyl (i-1) w := by
      ext; simp
    rw [e]
    have v : IsClopen ({a} : Set Toss) := ⟨isClosed_singleton,isOpen_discrete _⟩
    exact (v.preimage (continuous_apply i)).inter (ih _)

def fill (i : ℤ) (w : Word) : World := fun j => w.getD (i-j).toNat (false,false)

theorem page_congr (x y : World) (i : ℤ) (n : ℕ)
    (e : ∀ j : ℤ, i - n < j → j ≤ i → x j = y j) : page x i n = page y i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [page,page,e i (by omega) le_rfl,ih _ (fun _ _ _ => e _ (by omega) (by omega))]

theorem fill_page (i : ℤ) (w : Word) : page (fill i w) i w.length = w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,page]
    have e : fill i (a::w) i = a := by simp [fill,List.getD_cons_zero]
    rw [e,page_congr _ (fill (i-1) w),ih]
    intro j _ v
    unfold fill
    rw [show (i-j).toNat = (i-1-j).toNat+1 by
      rw [show i-j = i-1-j+((1:ℕ):ℤ) by omega,Int.toNat_add_nat (by omega)],List.getD_cons_succ]

end Line
end
end Eighteen
