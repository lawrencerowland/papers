import Coordinates
import Mathlib.Data.Real.Archimedean
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter
variable {P Q : Vec r → Prop} {y z : Vec r} {e : Pick r}

def bit (P : Prop) : ℝ := if P then 1 else 0

theorem yes {p : Prop} (h : p) : bit p = 1 := if_pos h

theorem no {p : Prop} (h : ¬p) : bit p = 0 := if_neg h

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

theorem bit_mono {p q : Prop} (d : p → q) : bit p ≤ bit q := by
  by_cases h : p
  · rw [yes h,yes (d h)]
  rw [no h]
  exact bit_nonneg _

def freq (A : Set ℕ) (b L : ℕ) := mean (fun j : Fin L => bit (b+j.val ∈ A))

def fraction (P : Vec r → Prop) (y : Vec r) (L : ℕ) :=
  mean (fun x : Sample r L => bit (P (shift y x)))

/- Positive upper Banach density. Each coordinate of the box
   can have its own start. All side lengths are L. -/
def large (P : Vec r → Prop) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ L > M, ∃ y, δ ≤ fraction P y L

def plentiful (A : Set ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ L > M, ∃ b, δ ≤ freq A b L

def fs (A : Set ℕ) (y : Vec r) := ∀ e : Pick r, e ≠ empty r → total y e ∈ A

def systems (A : Set ℕ) (r : ℕ) := large (fs (r:=r) A)

theorem enlarge (h : plentiful A) (s : A ⊆ B) : plentiful B := by
  obtain ⟨δ,p,h⟩ := h
  refine ⟨δ,p,fun M => ?_⟩
  obtain ⟨L,l,b,f⟩ := h M
  exact ⟨L,l,b,f.trans (mean_mono (fun _ => bit_mono (fun w => s w)))⟩

theorem weaker (h : large P) (d : ∀ y, P y → Q y) : large Q := by
  obtain ⟨δ,p,h⟩ := h
  refine ⟨δ,p,fun M => ?_⟩
  obtain ⟨L,l,y,f⟩ := h M
  exact ⟨L,l,y,f.trans (mean_mono (fun _ => bit_mono (d _)))⟩

theorem small (h : ¬plentiful A) (p : 0 < δ) :
    ∃ M, ∀ L : ℕ, M < L → ∀ b, freq A b L < δ := by
  by_contra! v
  exact h ⟨_,p,v⟩

theorem large_has (h : large P) : ∃ y, P y := by
  obtain ⟨δ,p,h⟩ := h
  obtain ⟨L,l,y,f⟩ := h 0
  letI : NeZero L := ⟨l.ne'⟩
  obtain ⟨x,u⟩ := attained (fun x : Sample r L => bit (P (shift y x)))
  refine ⟨shift y x,?_⟩
  by_contra d
  exact (not_le_of_gt p) ((f.trans u).trans_eq (no d))

theorem one_sum {t : Vec 1} : fs A t ↔ t 0 ∈ A := by
  have b : ∀ e : Pick 1, e ≠ empty 1 → total t e = t 0 := by
    intro e d
    obtain ⟨i,v⟩ := active d
    rw [Subsingleton.elim i 0] at v
    simp [total,v]
  constructor
  · intro w
    let z : Pick 1 := fun _ => true
    have u : z ≠ empty 1 := fun e => Bool.noConfusion (congrFun e 0)
    rw [← b z u]
    exact w _ u
  intro w e d
  rwa [b e d]

theorem first_dimension : systems A 1 ↔ plentiful A := by
  have k : ∀ (L : ℕ) (y : Vec 1), fraction (fs A) y L = freq A (y 0) L := by
    intro L y
    unfold fraction
    rw [mean_cons]
    simp only [one_sum,shift,first,mean_const]
    rfl
  constructor
  · rintro ⟨δ,p,h⟩
    refine ⟨_,p,fun M => ?_⟩
    obtain ⟨L,l,y,w⟩ := h M
    exact ⟨_,l,_,w.trans_eq (k L y)⟩
  rintro ⟨δ,p,h⟩
  refine ⟨_,p,fun M => ?_⟩
  obtain ⟨L,l,b,w⟩ := h M
  exact ⟨_,l,fun _ => b,by rw [k]; exact w⟩

theorem fs_more (x : ℕ) (y : Vec r) :
    fs A (put x y) ↔ fs A y ∧ ∀ e : Pick r, x + total y e ∈ A := by
  constructor
  · intro h
    constructor
    · intro e p
      have d : put false e ≠ empty (r+1) := by
        intro w
        exact p (funext fun i => (later false e i).symm.trans (congrFun w i.succ))
      simpa only [first_total,Bool.false_eq_true,if_false,zero_add] using h _ d
    intro e
    have d : put true e ≠ empty (r+1) := by
      intro w
      have z := congrFun w 0
      rw [first] at z
      exact Bool.noConfusion z
    simpa only [first_total,if_true] using h _ d
  rintro ⟨h,w⟩ t b
  rw [← complete t] at b ⊢
  rw [first_total]
  split
  · exact w _
  next u =>
    rw [Bool.eq_false_iff.mpr u] at b
    rw [zero_add]
    exact h _ (fun v => b (by rw [v,empty_cons]))

end FiniteSums

#print axioms FiniteSums.yes
#print axioms FiniteSums.no
#print axioms FiniteSums.bit_nonneg
#print axioms FiniteSums.bit_le
#print axioms FiniteSums.bit_mono
#print axioms FiniteSums.enlarge
#print axioms FiniteSums.weaker
#print axioms FiniteSums.small
#print axioms FiniteSums.large_has
#print axioms FiniteSums.one_sum
#print axioms FiniteSums.first_dimension
#print axioms FiniteSums.fs_more
